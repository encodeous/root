//! Routes recover once the outside stands still.
//!
//! The history of the network can be any run. Then links, costs and policies stand still, and
//! everybody advertises in [`round`]s in which everything arrives. After a number of rounds that
//! depends only on the number of routers, [`withdrawal`] and [`recovery`] hold at every moment.
use crate::network::*;
use crate::rounds::*;
use crate::settling::*;
use root::model::*;
use root::{Distance, OutgoingRequest, Policy, Route, Router, Update};
use vstd::laws_cmp::obeys_cmp;
use vstd::prelude::*;

verus! {

// What happens in a round.

/// One call to one router.
pub struct Turn<N, L, C> {
    pub node: N,
    pub event: Event<N, L, C>,
}

/// What the policy of each router may do with a table, as in [`step`].
pub type Policies<N, L, C> = spec_fn(N) -> spec_fn(N, Table<L, C>, Table<L, C>) -> bool;

pub open spec fn takes_turn<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    before: Network<N, L, C>,
    turn: Turn<N, L, C>,
    after: Network<N, L, C>,
) -> bool {
    let Turn { node, event } = turn;
    &&& acts(before, wiring, Action::Turn { node, event }, after)
    &&& step(before.routers[node], event, after.routers[node], policies(node))
}

/// These turns happen one after the other, and `run` is what the network is in between.
pub open spec fn plays_through<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    turns: Seq<Turn<N, L, C>>,
    run: Seq<Network<N, L, C>>,
) -> bool {
    &&& run.len() == turns.len() + 1
    &&& forall|i: int|
        0 <= i < turns.len() ==> takes_turn(
            wiring,
            policies,
            run[i],
            #[trigger] turns[i],
            run[i + 1],
        )
}

pub open spec fn plays<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    before: Network<N, L, C>,
    turns: Seq<Turn<N, L, C>>,
    after: Network<N, L, C>,
) -> bool {
    exists|run: Seq<Network<N, L, C>>| #[trigger]
        plays_through(wiring, policies, turns, run) && run.first() == before && run.last() == after
}

/// The router at the other end of this link has it as well, and `advertise` sends this update.
pub open spec fn is_told<N, L, C: Ord>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    at: End<N, L>,
    update: Update<N, C>,
) -> bool {
    admitted(network, wiring(at)) && network.routers[wiring(at).node].sends(update)
}

/// The update arrives at the end `at` in one of these turns.
pub open spec fn arrives_at<N, L, C>(
    turns: Seq<Turn<N, L, C>>,
    at: End<N, L>,
    update: Update<N, C>,
) -> bool {
    exists|i: int| 0 <= i < turns.len() && #[trigger] turns[i].node == at.node && (
    turns[i].event matches Event::ReceiveUpdate { link, update: u, .. } && link == at.link && u
        == update)
}

/// The request arrives at the other end of the link that `node` sends it over.
pub open spec fn request_arrives<N, L, C>(
    wiring: Wiring<N, L>,
    turns: Seq<Turn<N, L, C>>,
    node: N,
    sent: OutgoingRequest<N, L>,
) -> bool {
    let at = wiring(End { node, link: sent.link });
    exists|i: int| 0 <= i < turns.len() && #[trigger] turns[i] == (Turn {
        node: at.node,
        event: Event::<N, L, C>::ReceiveRequest { link: at.link, request: sent.request },
    })
}

/// Every router advertises, some perhaps more than once.
pub open spec fn all_advertise<N, L, C>(
    before: Network<N, L, C>,
    told: Seq<Turn<N, L, C>>,
) -> bool {
    &&& forall|i: int| 0 <= i < told.len() ==> (#[trigger] told[i]).event is Advertise
    &&& forall|n: N| #[trigger]
        before.routers.contains_key(n) ==> exists|i: int|
            0 <= i < told.len() && (#[trigger] told[i]).node == n
}

/// This update has a lower sequence number than the report that is there, and the other end still
/// offers a route.
pub open spec fn is_overtaken<N, L, C: Ord>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    at: End<N, L>,
    update: Update<N, C>,
) -> bool {
    let Update { destination, distance } = update;
    &&& distance matches Some(old) && network.routers[at.node].table(destination).is_late(
        at.link,
        old,
    )
    &&& exists|new: Distance<C>|
        #[trigger] is_told(network, wiring, at, Update { destination, distance: Some(new) })
}

/// No updates arrive but those that are sent in this round and overtaken ones, in any order.
pub open spec fn only_news<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    destination: N,
    before: Network<N, L, C>,
    updates: Seq<Turn<N, L, C>>,
) -> bool {
    forall|i: int|
        0 <= i < updates.len() ==> ((#[trigger] updates[i]).event matches Event::ReceiveUpdate {
            link,
            update,
            ..
        } && (update.destination == destination ==> {
            let at = End { node: updates[i].node, link };
            is_told(before, wiring, at, update) || is_overtaken(before, wiring, at, update)
        }))
}

/// Every update that is sent in this round arrives.
pub open spec fn all_news<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    destination: N,
    before: Network<N, L, C>,
    updates: Seq<Turn<N, L, C>>,
) -> bool {
    forall|at: End<N, L>, update: Update<N, C>|
        admitted(before, at) && update.destination == destination && #[trigger] is_told(
            before,
            wiring,
            at,
            update,
        ) ==> arrives_at(updates, at, update)
}

/// Every request that is sent in this round arrives, also where it is passed on to. Others may
/// arrive as well, if some router asks for the same number in this round. `heard` is the network
/// when all updates have arrived.
pub open spec fn requests_travel<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    destination: N,
    before: Network<N, L, C>,
    heard: Network<N, L, C>,
    requests: Seq<Turn<N, L, C>>,
) -> bool {
    &&& forall|n: N, sent: OutgoingRequest<N, L>| #[trigger]
        before.routers.contains_key(n) && #[trigger] before.routers[n].asks(sent)
            && sent.request.destination == destination ==> request_arrives(
            wiring,
            requests,
            n,
            sent,
        )
    &&& forall|i: int|
        0 <= i < requests.len() ==> ((#[trigger] requests[i]).event matches Event::ReceiveRequest {
            link,
            request,
        } && (request.destination == destination ==> {
            &&& heard.routers[requests[i].node].passes_on(link, request) matches Some(next)
                ==> request_arrives(wiring, requests, requests[i].node, next)
            // Some router asks for this number.
            &&& exists|n: N, sent: OutgoingRequest<N, L>|
                before.routers.contains_key(n) && #[trigger] before.routers[n].asks(sent)
                    && sent.request.destination == destination && sent.request.sequence
                    == request.sequence
        }))
}

/// One round, as far as it concerns `destination`. First every router advertises. Then all the
/// updates arrive, and then all the requests.
pub open spec fn round<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    destination: N,
    before: Network<N, L, C>,
    after: Network<N, L, C>,
) -> bool {
    exists|
        told: Seq<Turn<N, L, C>>,
        said: Network<N, L, C>,
        updates: Seq<Turn<N, L, C>>,
        heard: Network<N, L, C>,
        requests: Seq<Turn<N, L, C>>,
    |
        {
            &&& #[trigger] plays(wiring, policies, before, told, said)
            &&& #[trigger] plays(wiring, policies, said, updates, heard)
            &&& #[trigger] plays(wiring, policies, heard, requests, after)
            &&& all_advertise(before, told)
            &&& only_news(wiring, destination, before, updates)
            &&& all_news(wiring, destination, before, updates)
            &&& requests_travel(wiring, destination, before, heard, requests)
        }
}

/// `now` is a moment in a round that began at `before`. Perhaps not all has arrived yet.
pub open spec fn in_round<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    destination: N,
    before: Network<N, L, C>,
    now: Network<N, L, C>,
) -> bool {
    exists|
        told: Seq<Turn<N, L, C>>,
        said: Network<N, L, C>,
        updates: Seq<Turn<N, L, C>>,
        heard: Network<N, L, C>,
        requests: Seq<Turn<N, L, C>>,
    |
        {
            &&& #[trigger] plays(wiring, policies, before, told, said)
            &&& #[trigger] plays(wiring, policies, said, updates, heard)
            &&& #[trigger] plays(wiring, policies, heard, requests, now)
            &&& forall|i: int| 0 <= i < told.len() ==> (#[trigger] told[i]).event is Advertise
            // Updates arrive when all have advertised.
            &&& updates.len() == 0 || all_advertise(before, told)
            &&& only_news(wiring, destination, before, updates)
            &&& forall|i: int|
                0 <= i < requests.len() ==> (#[trigger] requests[i]).event is ReceiveRequest
        }
}

/// `moments[0]` is the end of the history. One round lies between each two moments.
pub open spec fn stands_still<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    destination: N,
    history: Seq<Network<N, L, C>>,
    moments: Seq<Network<N, L, C>>,
) -> bool {
    &&& is_run(wiring, history)
    &&& moments.len() > 0 && moments[0] == history.last()
    &&& joined(moments[0], wiring)
    &&& forall|k: int|
        0 <= k < moments.len() - 1 ==> round(
            wiring,
            policies,
            destination,
            #[trigger] moments[k],
            moments[k + 1],
        )
}

/// Both ends of each link have it. A router that is gone counts as one without links.
pub open spec fn joined<N, L, C>(network: Network<N, L, C>, wiring: Wiring<N, L>) -> bool {
    forall|n: N, l: L| #[trigger]
        network.routers.contains_key(n) && #[trigger] network.routers[n].links.contains(l) ==> {
            let end = End { node: n, link: l };
            admitted(network, wiring(end)) && wiring(wiring(end)) == end
        }
}

// Paths.

/// What `extend` answers at each end of a link.
pub type Extends<N, L, C> = spec_fn(End<N, L>, C) -> Option<C>;

/// Links lead from `node` to the destination, at most so many of them.
pub open spec fn connected<N, L, C>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    destination: N,
    node: N,
    links: nat,
) -> bool
    decreases links,
{
    network.routers.contains_key(node) && (node == destination || links > 0 && exists|l: L| #[trigger]
        network.routers[node].links.contains(l) && connected(
            network,
            wiring,
            destination,
            wiring(End { node, link: l }).node,
            (links - 1) as nat,
        ))
}

/// The costs on some way from the destination to `node`, over at most so many links, add up to
/// `cost`.
pub open spec fn adds_up<N, L, C>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    extends: Extends<N, L, C>,
    destination: N,
    node: N,
    links: nat,
    cost: C,
) -> bool
    decreases links,
{
    network.routers.contains_key(node) && (node == destination && cost
        == network.routers[node].zero || links > 0 && exists|l: L, before: C|
        network.routers[node].links.contains(l) && adds_up(
            network,
            wiring,
            extends,
            destination,
            wiring(End { node, link: l }).node,
            (links - 1) as nat,
            before,
        ) && #[trigger] extends(End { node, link: l }, before) == Some(cost))
}

/// The policy can use this link for every cost that may arrive over it: there is a sum, and it is
/// higher.
pub open spec fn usable<N, L, C: Ord>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    extends: Extends<N, L, C>,
    destination: N,
    end: End<N, L>,
) -> bool {
    &&& network.routers[end.node].links.contains(end.link)
    &&& forall|cost: C| #[trigger]
        adds_up(
            network,
            wiring,
            extends,
            destination,
            wiring(end).node,
            network.routers.len(),
            cost,
        ) ==> (extends(end, cost) matches Some(sum) && less(cost, sum))
}

/// Usable links lead from `node` to the destination, at most so many of them.
pub open spec fn has_path<N, L, C: Ord>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    extends: Extends<N, L, C>,
    destination: N,
    node: N,
    links: nat,
) -> bool
    decreases links,
{
    network.routers.contains_key(node) && (node == destination || links > 0 && exists|l: L| #[trigger]
        usable(network, wiring, extends, destination, End { node, link: l }) && has_path(
            network,
            wiring,
            extends,
            destination,
            wiring(End { node, link: l }).node,
            (links - 1) as nat,
        ))
}

/// Whatever hops the routers choose, a packet that is at `node` now gets to the destination after
/// at most so many links. None of the routers on its way lacks a hop.
pub open spec fn arrives<N, L, C: Ord>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    destination: N,
    node: N,
    links: nat,
) -> bool
    decreases links,
{
    node == destination || {
        &&& links > 0
        &&& exists|l: L| #[trigger] transfer(network, wiring, destination, End { node, link: l })
        &&& forall|l: L| #[trigger]
            transfer(network, wiring, destination, End { node, link: l }) ==> arrives(
                network,
                wiring,
                destination,
                wiring(End { node, link: l }).node,
                (links - 1) as nat,
            )
    }
}

// The conditions on a policy.

/// What `extend` answers for the reports of a table.
pub open spec fn answers_of<L, C>(
    extend: spec_fn(L, C) -> Option<C>,
    reports: Map<L, Report<C>>,
) -> Answers<L, C> {
    Map::new(reports.dom(), |link: L| extend(link, reports[link].distance.cost))
}

/// Over the same link, a cheaper report never makes a more expensive route.
pub open spec fn keeps_order<L, C: Ord>(extend: spec_fn(L, C) -> Option<C>) -> bool {
    forall|link: L, low: C, high: C|
        !less(high, low) ==> (#[trigger] extend(link, high) matches Some(sum) ==> less(high, sum)
            ==> (#[trigger] extend(link, low) matches Some(lower) && less(low, lower) && !less(
            sum,
            lower,
        )))
}

/// The policy selects a route if there is one, and it leaves the current one only for one that
/// costs no more.
pub open spec fn chooses_steadily<L, C: Ord>(
    extend: spec_fn(L, C) -> Option<C>,
    before: Table<L, C>,
    after: Table<L, C>,
) -> bool {
    let answers = answers_of(extend, after.reports);
    &&& after.consistent(answers)
    &&& forall|route: Route<L, C>| #[trigger]
        after.selectable(answers, route) ==> {
            &&& after.selected is Some
            &&& before.selected matches Some(current) ==> current.link == route.link ==> !less(
                route.cost,
                after.selected.unwrap().cost,
            )
        }
}

/// What recovery needs of a policy.
pub open spec fn steady<N, L, C: Ord>(
    choice: spec_fn(N, Table<L, C>, Table<L, C>) -> bool,
    extend: spec_fn(L, C) -> Option<C>,
) -> bool {
    &&& keeps_order(extend)
    &&& forall|d: N, before: Table<L, C>, after: Table<L, C>| #[trigger]
        choice(d, before, after) ==> chooses_steadily(extend, before, after)
}

/// The answers at one router.
pub open spec fn extend_at<N, L, C>(extends: Extends<N, L, C>, node: N) -> spec_fn(L, C) -> Option<
    C,
> {
    |link: L, cost: C| extends(End { node, link }, cost)
}

// The conditions on the outside.

/// A destination that starts again takes a sequence number at least as high as the last one.
pub open spec fn number_is_kept<N, L, C>(run: Seq<Network<N, L, C>>, destination: N) -> bool {
    forall|i: int|
        0 <= i < run.len() - 1 && (#[trigger] run[i]).routers.contains_key(destination) ==> run[i
            + 1].routers[destination].sequence >= run[i].routers[destination].sequence
}

/// Every router has room for all others, and its requests can pass through all of them but the
/// destination and itself.
pub open spec fn limits_suffice<N, L, C>(network: Network<N, L, C>) -> bool {
    forall|n: N| #[trigger]
        network.routers.contains_key(n) ==> {
            &&& network.routers[n].limits.destinations + 1 >= network.routers.len()
            &&& network.routers[n].limits.request_forwards + 2 >= network.routers.len()
        }
}

// The results.

/// **Withdrawal.** A router that no links connect with the destination has no hop for it, after as
/// many rounds as there are routers. That is so for any policies, and at every later moment.
///
/// A destination that is gone has no links, or it never was there.
pub proof fn withdrawal<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    destination: N,
    history: Seq<Network<N, L, C>>,
    moments: Seq<Network<N, L, C>>,
    moment: int,
    now: Network<N, L, C>,
    node: N,
)
    requires
        obeys_cmp::<C>(),
        stands_still(wiring, policies, destination, history, moments),
        moments[0].routers.contains_key(node),
        forall|links: nat| !connected(moments[0], wiring, destination, node, links),
        moments[0].routers.len() <= moment < moments.len(),
        now == moments[moment] || in_round(wiring, policies, destination, moments[moment], now),
    ensures
        now.routers[node].table(destination).hops.len() == 0,
{
    history_is_sound(wiring, history, destination, history.len() - 1);
    a_round_begins(wiring, policies, destination, moments[moment]);
    if moments[0].routers.contains_key(destination) {
        nothing_is_left(wiring, policies, destination, moments, moment, now, node);
    } else {
        nobody_knows_it(wiring, policies, destination, moments, moment);
        let parts = moment_parts(wiring, policies, destination, moments[moment], now);
        assert(now.routers.contains_key(node));
    }
}

/// **Recovery.** From a router with a path to the destination, packets arrive there, whatever hops
/// the routers choose. With `n` routers that is so after `n * (n + 2)` rounds, and at every later
/// moment, also in the middle of a round.
pub proof fn recovery<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    extends: Extends<N, L, C>,
    destination: N,
    history: Seq<Network<N, L, C>>,
    moments: Seq<Network<N, L, C>>,
    moment: int,
    now: Network<N, L, C>,
    node: N,
    links: nat,
)
    requires
        obeys_cmp::<C>(),
        stands_still(wiring, policies, destination, history, moments),
        number_is_kept(history, destination),
        moments[0].routers[destination].sequence + moments.len() <= u64::MAX,
        limits_suffice(moments[0]),
        forall|n: N| #[trigger]
            moments[0].routers.contains_key(n) ==> steady(policies(n), extend_at(extends, n)),
        has_path(moments[0], wiring, extends, destination, node, links),
        moments[0].routers.len() * (moments[0].routers.len() + 2) <= moment < moments.len(),
        now == moments[moment] || in_round(wiring, policies, destination, moments[moment], now),
    ensures
        arrives(now, wiring, destination, node, (moments[0].routers.len() - 1) as nat),
{
    history_is_sound(wiring, history, destination, history.len() - 1);
    a_round_begins(wiring, policies, destination, moments[moment]);
    a_path_ends_there(moments[0], wiring, extends, destination, node, links);
    they_recover(wiring, policies, extends, destination, moments, moment, now, node, links);
}

proof fn a_path_ends_there<N, L, C: Ord>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    extends: Extends<N, L, C>,
    destination: N,
    node: N,
    links: nat,
)
    requires
        has_path(network, wiring, extends, destination, node, links),
    ensures
        network.routers.contains_key(destination),
    decreases links,
{
    if node != destination {
        let l = choose|l: L| #[trigger]
            usable(network, wiring, extends, destination, End { node, link: l }) && has_path(
                network,
                wiring,
                extends,
                destination,
                wiring(End { node, link: l }).node,
                (links - 1) as nat,
            );
        let next = wiring(End { node, link: l }).node;
        a_path_ends_there(network, wiring, extends, destination, next, (links - 1) as nat);
    }
}

// The link to the code.

/// What recovery needs of the caller's policy, for lists of routes without duplicates. `kept` is
/// what stays true of it while the network stands still, for example its costs. `extend` is what it
/// answers as long as this is so.
#[verifier::prophetic]
pub open spec fn is_steady<P: Policy>(
    kept: spec_fn(P) -> bool,
    extend: spec_fn(P::Link, P::Cost) -> Option<P::Cost>,
) -> bool {
    &&& keeps_order(extend)
    &&& select_keeps(kept)
    &&& forall|policy: P, link: P::Link, cost: P::Cost, answer: Option<P::Cost>|
        kept(policy) && #[trigger] call_ensures(P::extend, (&policy, &link, &cost), answer)
            ==> answer == extend(link, cost)
    // It selects a route if there is one, and none that costs more than the current one.
    &&& forall|
        policy: &mut P,
        destination: P::Node,
        current: Option<usize>,
        routes: &[Route<P::Link, P::Cost>],
        choice: Option<usize>,
    |
        kept(*policy) && #[trigger] call_ensures(
            P::select,
            (policy, &destination, current, routes),
            choice,
        ) && routes@.len() > 0 && routes@.no_duplicates() ==> (choice matches Some(new) && new
            < routes@.len() && (
        current matches Some(old) ==> old < routes@.len() ==> !less(
            routes@[old as int].cost,
            routes@[new as int].cost,
        )))
}

/// Each call to a router is a turn. The choices of its policy are those of its first value,
/// as long as nothing but `select` changes it.
pub proof fn a_call_is_a_turn<P: Policy>(
    network: Network<P::Node, P::Link, P::Cost>,
    wiring: Wiring<P::Node, P::Link>,
    policies: Policies<P::Node, P::Link, P::Cost>,
    first: P,
    before: Router<P>,
    event: Event<P::Node, P::Link, P::Cost>,
    after: Router<P>,
)
    requires
        network.routers.contains_key(before@.node),
        network.routers[before@.node] == before@,
        policies(before@.node) == choices(first),
        only_selected(first, before.spec_policy()),
        before.turns_into(event, after),
        genuine(network, wiring, before@.node, event),
        fresh(network, before@.node, event),
    ensures
        takes_turn(
            wiring,
            policies,
            network,
            Turn { node: before@.node, event },
            with_turn(network, before@.node, event, after@),
        ),
        only_selected(first, after.spec_policy()),
{
    let node = before@.node;
    assert(step(before@, event, after@, any_choice()));
    assert forall|d: P::Node, t: Table<P::Link, P::Cost>, u: Table<P::Link, P::Cost>| #[trigger]
        choices(before.spec_policy())(d, t, u) implies choices(first)(d, t, u) by {}
    assert(step(before@, event, after@, policies(node)));
}

/// So the choices of a steady policy are steady for [`recovery`].
pub proof fn a_steady_policy_chooses_steadily<P: Policy>(
    policy: P,
    kept: spec_fn(P) -> bool,
    extend: spec_fn(P::Link, P::Cost) -> Option<P::Cost>,
)
    requires
        is_steady(kept, extend),
        kept(policy),
    ensures
        steady(choices(policy), extend),
{
    assert forall|
        d: P::Node,
        before: Table<P::Link, P::Cost>,
        after: Table<P::Link, P::Cost>,
    | #[trigger] choices(policy)(d, before, after) implies chooses_steadily(
        extend,
        before,
        after,
    ) by {
        let (asked, answers, current, routes, choice) = choose|
            asked: &mut P,
            answers: Answers<P::Link, P::Cost>,
            current: Option<usize>,
            routes: &[Route<P::Link, P::Cost>],
            choice: Option<usize>,
        |
            #![trigger
                answered(*asked, after, answers),
                call_ensures(P::select, (asked, &d, current, routes), choice)]
            {
                &&& only_selected(policy, *asked)
                &&& answered(*asked, after, answers)
                &&& forall|route: Route<P::Link, P::Cost>| #[trigger]
                    routes@.contains(route) <==> after.selectable(answers, route)
                &&& routes@.no_duplicates()
                &&& points_to(current, routes@, before.selected)
                &&& call_ensures(P::select, (asked, &d, current, routes), choice)
                &&& after.selected == match choice {
                    Some(i) if i < routes@.len() => Some(routes@[i as int]),
                    _ => None,
                }
            };
        assert(kept(*asked));
        assert forall|link: P::Link| #[trigger] answers.contains_key(link) implies answers[link]
            == extend(link, after.reports[link].distance.cost) by {
            assert(after.reports.contains_key(link));
        }
        assert(answers =~= answers_of(extend, after.reports));
        assert forall|route: Route<P::Link, P::Cost>| #[trigger]
            after.selectable(answers, route) implies {
            &&& after.selected is Some
            &&& before.selected matches Some(old) ==> old.link == route.link ==> !less(
                route.cost,
                after.selected.unwrap().cost,
            )
        } by {
            assert(routes@.contains(route));
            if let Some(old) = before.selected {
                if old.link == route.link {
                    let i = routes@.index_of(route);
                    assert(current is Some);
                    let same = routes@[current.unwrap() as int];
                    assert(routes@.contains(same));
                    assert(same == route);
                }
            }
        }
    }
}

} // verus!
