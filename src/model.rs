//! What a router does. [`step`] is the contract of every call that changes a
//! [`Router`](crate::Router), and [`lawful_types`] is all that it assumes about the caller's types.
pub use crate::destination::Report;
pub use crate::router::Event;
use crate::{Distance, Limits, OutgoingRequest, Policy, Request, Route, Update};
use core::cmp::Ordering;
use vstd::laws_cmp::*;
use vstd::laws_eq::*;
use vstd::pervasive::obeys_clone_eq;
use vstd::prelude::*;
use vstd::std_specs::cmp::OrdSpec;

verus! {

/// `Ord`, `Eq` and `Clone` of the caller's types keep their usual promises.
#[verifier::prophetic]
pub open spec fn lawful_types<P: Policy>() -> bool {
    // Nodes are in a total order, and only a node itself is equal to it.
    &&& obeys_cmp::<P::Node>() && obeys_cmp_concrete_eq::<P::Node>()
    &&& obeys_concrete_eq::<P::Link>()
    // Different costs may be equal in the order.
    &&& obeys_cmp::<P::Cost>()
    // A clone equals its original.
    &&& obeys_clone_eq::<P::Node>() && obeys_clone_eq::<P::Link>() && obeys_clone_eq::<P::Cost>()
}

// How distances compare.

pub open spec fn less<C: Ord>(a: C, b: C) -> bool {
    a.cmp_spec(&b) == Ordering::Less
}

/// A newer sequence number wins even at a higher cost. At the same number the cost must be
/// strictly lower.
pub open spec fn better<C: Ord>(a: Distance<C>, b: Distance<C>) -> bool {
    a.sequence > b.sequence || (a.sequence == b.sequence && less(a.cost, b.cost))
}

/// Everything beats `None`, which stands for "nothing so far".
pub open spec fn beats<C: Ord>(a: Distance<C>, b: Option<Distance<C>>) -> bool {
    b matches Some(b) ==> better(a, b)
}

/// The better one of the two, and the old one if they are equal.
pub open spec fn best<C: Ord>(old: Option<Distance<C>>, new: Option<Distance<C>>) -> Option<
    Distance<C>,
> {
    match new {
        Some(d) if beats(d, old) => new,
        _ => old,
    }
}

// What a router knows.

pub struct State<N, L, C> {
    pub node: N,
    pub zero: C,
    pub limits: Limits,
    /// The router's own sequence number as a destination.
    pub sequence: u64,
    pub links: Set<L>,
    pub tables: Map<N, Table<L, C>>,
}

/// What a router knows about one destination.
pub struct Table<L, C> {
    /// The last update over each link, if it was not a withdrawal.
    pub reports: Map<L, Report<C>>,
    /// The best distance that this router ever advertised. It only improves.
    pub best_advertised: Option<Distance<C>>,
    /// The route that the policy selected. It is the one that the router advertises.
    pub selected: Option<Route<L, C>>,
    /// All routes that are safe to use.
    pub hops: Seq<Route<L, C>>,
    /// Routes that are missing from the hops only because of what was advertised before.
    pub blocked: Seq<Route<L, C>>,
}

pub open spec fn started<N, L, C>(node: N, zero: C, sequence: u64, limits: Limits) -> State<
    N,
    L,
    C,
> {
    State { node, zero, limits, sequence, links: Set::empty(), tables: Map::empty() }
}

pub open spec fn empty_table<L, C>() -> Table<L, C> {
    Table {
        reports: Map::empty(),
        best_advertised: None,
        selected: None,
        hops: Seq::empty(),
        blocked: Seq::empty(),
    }
}

// Which routes are safe.

pub open spec fn reported<L, C>(route: Route<L, C>) -> Distance<C> {
    Distance { sequence: route.sequence, cost: route.reported }
}

pub open spec fn total<L, C>(route: Route<L, C>) -> Distance<C> {
    Distance { sequence: route.sequence, cost: route.cost }
}

/// What the policy's `extend` answered for the report of each link.
pub type Answers<L, C> = Map<L, Option<C>>;

impl<L, C: Ord> Table<L, C> {
    /// The policy has a cost for the report of this link, and it is strictly worse.
    pub open spec fn extended(self, answers: Answers<L, C>, route: Route<L, C>) -> bool {
        &&& self.reports.contains_key(route.link)
        &&& reported(route) == self.reports[route.link].distance
        &&& answers[route.link] == Some(route.cost)
        &&& less(route.reported, route.cost)
    }

    /// The policy may select this route: the report beats everything that this router ever
    /// advertised.
    pub open spec fn selectable(self, answers: Answers<L, C>, route: Route<L, C>) -> bool {
        self.extended(answers, route) && beats(reported(route), self.best_advertised)
    }

    /// What the router would advertise now to its neighbours.
    pub open spec fn offer(self) -> Option<Distance<C>> {
        match self.selected {
            Some(route) => Some(total(route)),
            None => None,
        }
    }

    /// Packets may use this route. It stays safe when the offer is advertised.
    pub open spec fn safe(self, answers: Answers<L, C>, route: Route<L, C>) -> bool {
        self.selectable(answers, route) && beats(reported(route), self.offer())
    }

    /// The report beats the present offer, but not what the router once advertised. A newer
    /// sequence number helps.
    pub open spec fn is_blocked(self, answers: Answers<L, C>, route: Route<L, C>) -> bool {
        &&& self.extended(answers, route)
        &&& beats(reported(route), self.offer())
        &&& !beats(reported(route), self.best_advertised)
    }

    /// The selection is one of the selectable routes or none, and the hops are all safe routes.
    pub open spec fn consistent(self, answers: Answers<L, C>) -> bool {
        &&& answers.dom() == self.reports.dom()
        &&& self.selected matches Some(route) ==> self.selectable(answers, route)
        &&& forall|route: Route<L, C>| #[trigger]
            self.hops.contains(route) <==> self.safe(answers, route)
        &&& self.hops.no_duplicates()
        &&& forall|route: Route<L, C>| #[trigger]
            self.blocked.contains(route) <==> self.is_blocked(answers, route)
    }

    /// A router forgets a destination without reports that it never advertised.
    pub open spec fn is_remembered(self) -> bool {
        self.reports != Map::<L, Report<C>>::empty() || self.best_advertised is Some
    }

    /// A router advertises its offer. It withdraws only what it may have offered before.
    pub open spec fn announces(self, distance: Option<Distance<C>>) -> bool {
        distance == self.offer() && (distance is Some || self.best_advertised is Some)
    }

    /// The router asks over the links of its blocked routes for the next sequence number. There is
    /// none after the highest.
    pub open spec fn needs(self, link: L, sequence: u64) -> bool {
        &&& exists|i: int|
            0 <= i < self.blocked.len() && (#[trigger] self.blocked[i]).link == link
        &&& self.best_advertised matches Some(old) && sequence == old.sequence + 1
    }

    /// The time of a report is over at this time.
    pub open spec fn expires(self, time: u64) -> bool {
        exists|link: L| #[trigger]
            self.reports.contains_key(link) && self.reports[link].expires_at == time
    }

    // What an event changes.

    /// An update that is late: over the same link came a newer sequence number.
    pub open spec fn is_late(self, link: L, distance: Distance<C>) -> bool {
        self.reports.contains_key(link) && distance.sequence < self.reports[link].distance.sequence
    }

    pub open spec fn next_reports<N>(self, event: Event<N, L, C>) -> Map<L, Report<C>> {
        let old = self.reports;
        match event {
            Event::RemoveLink { link } => old.remove(link),
            Event::Expire { now } => old.filter_keys(|link: L| old[link].expires_at > now),
            Event::ReceiveUpdate { link, update, expires_at } => match update.distance {
                Some(distance) if self.is_late(link, distance) => old,
                Some(distance) => old.insert(link, Report { distance, expires_at }),
                None => old.remove(link),
            },
            _ => old,
        }
    }

    /// The policy is asked again if something may have changed.
    pub open spec fn reconsiders<N>(self, event: Event<N, L, C>) -> bool {
        event is Reevaluate || event is ReceiveUpdate || self.next_reports(event) != self.reports
    }
}

/// What an event does to one table that it is about. Advertising an offer that is better than all
/// before raises the bar for later reports. `chosen` says what the policy may do.
pub open spec fn table_step<N, L, C: Ord>(
    destination: N,
    before: Table<L, C>,
    event: Event<N, L, C>,
    after: Table<L, C>,
    chosen: spec_fn(N, Table<L, C>, Table<L, C>) -> bool,
) -> bool {
    &&& after.reports == before.next_reports(event)
    &&& after.best_advertised == if event is Advertise {
        best(before.best_advertised, before.offer())
    } else {
        before.best_advertised
    }
    &&& if before.reconsiders(event) {
        chosen(destination, before, after)
    } else {
        after == Table {
            reports: after.reports,
            best_advertised: after.best_advertised,
            ..before
        }
    }
}

impl<N, L, C: Ord> State<N, L, C> {
    pub open spec fn own_distance(self) -> Distance<C> {
        Distance { sequence: self.sequence, cost: self.zero }
    }

    /// An unknown destination has an empty table.
    pub open spec fn table(self, destination: N) -> Table<L, C> {
        if self.tables.contains_key(destination) {
            self.tables[destination]
        } else {
            empty_table()
        }
    }

    pub open spec fn expires(self, time: u64) -> bool {
        exists|d: N| #[trigger] self.tables.contains_key(d) && self.tables[d].expires(time)
    }

    /// An update counts if it comes over a live link and there is room for its destination.
    pub open spec fn accepts(self, link: L, update: Update<N, C>) -> bool {
        &&& self.links.contains(link)
        &&& update.destination != self.node
        &&& self.tables.contains_key(update.destination) || (update.distance is Some
            && self.tables.len() < self.limits.destinations)
    }

    /// `advertise` sends this update over every link. The router always offers itself.
    pub open spec fn sends(self, update: Update<N, C>) -> bool {
        if update.destination == self.node {
            update.distance == Some(self.own_distance())
        } else {
            self.tables.contains_key(update.destination) && self.tables[update.destination].announces(
                update.distance,
            )
        }
    }

    /// `advertise` sends this request.
    pub open spec fn asks(self, outgoing: OutgoingRequest<N, L>) -> bool {
        let request = outgoing.request;
        &&& self.tables.contains_key(request.destination)
        &&& self.tables[request.destination].needs(outgoing.link, request.sequence)
        &&& request.forwards == self.limits.request_forwards
    }

    /// The router passes a request on over its selected route, or over another hop if it came from
    /// there. It doesn't if the route is new enough already.
    pub open spec fn passes_on(self, link: L, request: Request<N>) -> Option<
        OutgoingRequest<N, L>,
    > {
        let table = self.table(request.destination);
        let others = table.hops.filter(|hop: Route<L, C>| hop.link != link);
        match table.selected {
            Some(route) if self.links.contains(link) && request.destination != self.node
                && others.len() > 0 && route.sequence < request.sequence && request.forwards
                > 0 => Some(
                OutgoingRequest {
                    link: if route.link != link {
                        route.link
                    } else {
                        others[0].link
                    },
                    request: Request { forwards: (request.forwards - 1) as u32, ..request },
                },
            ),
            _ => None,
        }
    }

    pub open spec fn next_links(self, event: Event<N, L, C>) -> Set<L> {
        match event {
            Event::AddLink { link } => self.links.insert(link),
            Event::RemoveLink { link } => self.links.remove(link),
            _ => self.links,
        }
    }

    /// A request raises the number by at most one, whatever it asks for.
    pub open spec fn next_sequence(self, event: Event<N, L, C>) -> u64 {
        match event {
            Event::ReceiveRequest { link, request } if self.links.contains(link)
                && request.destination == self.node && request.sequence > self.sequence =>
                (self.sequence + 1) as u64,
            _ => self.sequence,
        }
    }

    /// Whether the event is about this destination.
    pub open spec fn touches(self, event: Event<N, L, C>, destination: N) -> bool {
        match event {
            Event::ReceiveUpdate { link, update, .. } => update.destination == destination
                && self.accepts(link, update),
            Event::AddLink { .. } | Event::ReceiveRequest { .. } => false,
            _ => self.tables.contains_key(destination),
        }
    }
}

/// One call turns `before` into `after`. `chosen` says what the policy may do with the table of a
/// destination.
pub open spec fn step<N, L, C: Ord>(
    before: State<N, L, C>,
    event: Event<N, L, C>,
    after: State<N, L, C>,
    chosen: spec_fn(N, Table<L, C>, Table<L, C>) -> bool,
) -> bool {
    &&& after == State {
        links: before.next_links(event),
        sequence: before.next_sequence(event),
        tables: after.tables,
        ..before
    }
    &&& forall|d: N|
        if before.touches(event, d) {
            table_step(d, before.table(d), event, #[trigger] after.table(d), chosen)
        } else {
            after.table(d) == before.table(d)
        }
    &&& forall|d: N| #[trigger]
        after.tables.contains_key(d) <==> after.table(d).is_remembered()
}

// What the policy does.

/// The table follows from what this policy answers for each report.
#[verifier::prophetic]
pub open spec fn answered<P: Policy>(
    policy: P,
    table: Table<P::Link, P::Cost>,
    answers: Answers<P::Link, P::Cost>,
) -> bool {
    &&& table.consistent(answers)
    &&& forall|link: P::Link| #[trigger] table.reports.contains_key(link) ==> call_ensures(
        P::extend,
        (&policy, &link, &table.reports[link].distance.cost),
        answers[link],
    )
}

/// Some policy value has answered so. A router keeps to its answers until it asks again.
#[verifier::prophetic]
pub open spec fn follows_policy<P: Policy>(table: Table<P::Link, P::Cost>) -> bool {
    exists|policy: P, answers: Answers<P::Link, P::Cost>| #[trigger]
        answered(policy, table, answers)
}

/// `current` is the index of the route with the same link as `selected`, if there is one.
pub open spec fn points_to<L, C>(
    current: Option<usize>,
    routes: Seq<Route<L, C>>,
    selected: Option<Route<L, C>>,
) -> bool {
    match current {
        Some(i) => i < routes.len() && selected is Some && routes[i as int].link
            == selected.unwrap().link,
        None => forall|i: int|
            0 <= i < routes.len() ==> selected is None || (#[trigger] routes[i]).link
                != selected.unwrap().link,
    }
}

/// The policy chose the route that is selected in `after`. It could see all selectable routes, each
/// of them once, and which of them uses the link that was selected before.
#[verifier::prophetic]
pub open spec fn chosen_by_policy<P: Policy>(
    start: P,
    destination: P::Node,
    before: Table<P::Link, P::Cost>,
    after: Table<P::Link, P::Cost>,
) -> bool {
    exists|
        policy: &mut P,
        answers: Answers<P::Link, P::Cost>,
        current: Option<usize>,
        routes: &[Route<P::Link, P::Cost>],
        choice: Option<usize>,
    |
        #![trigger
            answered(*policy, after, answers),
            call_ensures(P::select, (policy, &destination, current, routes), choice)]
        {
            &&& only_selected(start, *policy)
            &&& answered(*policy, after, answers)
            &&& forall|route: Route<P::Link, P::Cost>| #[trigger]
                routes@.contains(route) <==> after.selectable(answers, route)
            &&& routes@.no_duplicates()
            &&& points_to(current, routes@, before.selected)
            &&& call_ensures(P::select, (policy, &destination, current, routes), choice)
            &&& after.selected == match choice {
                Some(i) if i < routes@.len() => Some(routes@[i as int]),
                _ => None,
            }
        }
}

#[verifier::prophetic]
pub open spec fn choices<P: Policy>(start: P) -> spec_fn(
    P::Node,
    Table<P::Link, P::Cost>,
    Table<P::Link, P::Cost>,
) -> bool {
    |destination, before, after| chosen_by_policy(start, destination, before, after)
}

/// Between these two values the policy was changed only by its own `select`: whatever `select`
/// keeps is still true.
#[verifier::prophetic]
pub open spec fn only_selected<P: Policy>(before: P, after: P) -> bool {
    forall|kept: spec_fn(P) -> bool| #[trigger] kept(before) && select_keeps(kept) ==> kept(after)
}

#[verifier::prophetic]
pub open spec fn select_keeps<P: Policy>(kept: spec_fn(P) -> bool) -> bool {
    forall|
        policy: &mut P,
        destination: &P::Node,
        current: Option<usize>,
        routes: &[Route<P::Link, P::Cost>],
        choice: Option<usize>,
    |
        kept(*policy) && #[trigger] call_ensures(
            P::select,
            (policy, destination, current, routes),
            choice,
        ) ==> kept(*final(policy))
}

/// Nothing is left in a table that a router forgets.
pub proof fn forgetting_loses_nothing<L, C: Ord>(table: Table<L, C>, answers: Answers<L, C>)
    requires
        table.consistent(answers),
        !table.is_remembered(),
    ensures
        table == empty_table::<L, C>(),
{
    assert(table.hops.len() > 0 ==> table.hops.contains(table.hops[0]));
    assert(table.blocked.len() > 0 ==> table.blocked.contains(table.blocked[0]));
    assert(table.hops =~= Seq::empty() && table.blocked =~= Seq::empty());
}

/// Advertising changes neither the hops nor what is blocked, since every hop beats the offer
/// already.
pub proof fn advertising_keeps_hops<L, C: Ord>(table: Table<L, C>, answers: Answers<L, C>)
    requires
        obeys_cmp::<C>(),
        table.consistent(answers),
    ensures
        (Table { best_advertised: best(table.best_advertised, table.offer()), ..table }).consistent(
            answers,
        ),
{
    crate::lemmas::better_is_transitive::<C>();
    let after = Table { best_advertised: best(table.best_advertised, table.offer()), ..table };
    assert forall|route: Route<L, C>| #[trigger]
        after.hops.contains(route) <==> after.safe(answers, route) by {
        assert(table.hops.contains(route) <==> table.safe(answers, route));
    }
    assert forall|route: Route<L, C>| #[trigger]
        after.blocked.contains(route) <==> after.is_blocked(answers, route) by {
        assert(table.blocked.contains(route) <==> table.is_blocked(answers, route));
    }
}

} // verus!
