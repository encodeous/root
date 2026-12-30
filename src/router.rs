//! The router: one node's part of the routing algorithm.
use crate::destination::{copy, filtered, Destination};
#[cfg(verus_keep_ghost)]
use crate::{lemmas::*, model::*};
use crate::{Advertisement, Distance, Limits, OutgoingRequest, Policy, Request, Route, Update};
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::{btree::*, iter::IteratorSpec};

verus! {

broadcast use {group_btree_axioms, vstd::seq_lib::lemma_seq_contains_after_push};

/// One call to a router.
pub enum Event<N, L, C> {
    AddLink { link: L },
    RemoveLink { link: L },
    Reevaluate,
    ReceiveUpdate { link: L, update: Update<N, C>, expires_at: u64 },
    ReceiveRequest { link: L, request: Request<N> },
    Expire { now: u64 },
    Advertise,
}

/// One node of a network. It learns routes from its neighbours and tells them its own.
///
/// It is I/O-free and reads no clock. The caller hands over what arrives, sends what
/// [`advertise`](Self::advertise) returns, and forwards packets over the
/// [`next_hops`](Self::next_hops).
///
/// # What the caller has to do
///
/// Packets never go in a circle if every caller in the network keeps to this:
///
/// 1. **Costs.** All routers order costs the same way, and no stored value changes, see
///    [`Policy`].
/// 2. **Links.** A name stands for one connection to one neighbour. When it leads elsewhere or
///    either end starts again, both ends remove it and add one with a new name.
/// 3. **Restart.** Nothing that was made before a restart is sent after it.
/// 4. **Updates** arrive as they were sent, over the link that they were sent over. They may
///    be lost, repeated, late or in another order.
/// 5. **Packets** go only over the present `next_hops`. Look them up when the packet leaves.
///    Refuse packets that arrive over a link that the router does not have.
/// 6. **One table.** A packet stays in one routing table. If a node takes part in several,
///    with one `Router` for each, a packet doesn't change between them on its way.
///
/// This is about the routes at one moment. While they change, a packet on its way can meet a
/// node again, so packets need a limit for their hops.
pub struct Router<P: Policy> {
    policy: P,
    node: P::Node,
    zero: P::Cost,
    limits: Limits,
    sequence: u64,
    links: Vec<P::Link>,
    tables: BTreeMap<P::Node, Destination<P>>,
}

#[cfg(verus_keep_ghost)]
impl<P: Policy> View for Router<P> {
    type V = State<P::Node, P::Link, P::Cost>;

    closed spec fn view(&self) -> State<P::Node, P::Link, P::Cost> {
        State {
            node: self.node,
            zero: self.zero,
            limits: self.limits,
            sequence: self.sequence,
            links: self.links@.to_set(),
            tables: self.tables@.map_values(|table: Destination<P>| table@),
        }
    }
}

impl<P: Policy> Router<P> {
    /// True of every router: `new` makes it so, and every call keeps it.
    #[verifier::prophetic]
    pub closed spec fn valid(self) -> bool {
        &&& lawful_types::<P>()
        &&& btree_map_inv(&self.tables)
        &&& !self.tables@.contains_key(self.node)
        &&& forall|d: P::Node| #[trigger]
            self.tables@.contains_key(d) ==> self.tables@[d].ok()
                && self.tables@[d]@.is_remembered()
    }

    pub closed spec fn spec_policy(self) -> P {
        self.policy
    }

    /// The contract of every call that changes a router: a [`step`] of the model that goes by the
    /// policy, and only `select` changes the policy.
    #[verifier::prophetic]
    pub open spec fn turns_into(
        self,
        event: Event<P::Node, P::Link, P::Cost>,
        after: Self,
    ) -> bool {
        &&& after.valid()
        &&& step(self@, event, after@, choices(self.spec_policy()))
        &&& only_selected(self.spec_policy(), after.spec_policy())
        &&& event is AddLink || event is ReceiveRequest || event is Advertise
            ==> after.spec_policy() == self.spec_policy()
    }

    /// Makes a router without links and routes.
    ///
    /// `node` is this router's own name as a destination. `sequence` is its first sequence
    /// number. Any number is safe, but after a restart it should be at least as high as the
    /// last [`sequence`](Self::sequence). Routers that advertised a higher one accept no route to
    /// this router until it has caught up, and it only goes up by one for each request. Start far
    /// below `u64::MAX`, since there is no number after it.
    pub fn new(node: P::Node, sequence: u64, policy: P, limits: Limits) -> (router: Self)
        requires
            lawful_types::<P>(),
        ensures
            router.valid(),
            router.spec_policy() == policy,
            call_ensures(P::zero, (&policy,), router@.zero),
            router@ == started::<P::Node, P::Link, P::Cost>(node, router@.zero, sequence, limits),
    {
        let zero = policy.zero();
        let (links, tables) = (Vec::new(), BTreeMap::new());
        let router = Router { policy, node, zero, limits, sequence, links, tables };
        assert(router@.links =~= Set::empty() && router@.tables =~= Map::empty());
        router
    }

    /// Adds a link to a neighbour. Nothing happens if the router has it already.
    pub fn add_link(&mut self, link: P::Link)
        requires
            old(self).valid(),
        ensures
            old(self).turns_into(Event::AddLink { link }, *final(self)),
    {
        self.turn(Event::AddLink { link });
    }

    /// Removes a link and all routes over it.
    pub fn remove_link(&mut self, link: &P::Link)
        requires
            old(self).valid(),
        ensures
            old(self).turns_into(Event::RemoveLink { link: *link }, *final(self)),
    {
        self.turn(Event::RemoveLink { link: copy(link) });
    }

    /// Asks the policy again about all routes. Call it when its answers may have changed, for
    /// example because the cost of a link did.
    pub fn reevaluate(&mut self)
        requires
            old(self).valid(),
        ensures
            old(self).turns_into(Event::Reevaluate, *final(self)),
    {
        self.turn(Event::Reevaluate);
    }

    /// Takes in an [`Update`] that arrived over `link`.
    ///
    /// The report counts until [`expire`](Self::expire) is called with a time of at least
    /// `expires_at`, or until the next update replaces it. The unit of time is up to the
    /// caller.
    ///
    /// The update is ignored if the router doesn't have the link, if it is about the router
    /// itself, or if it is about a new destination and [`Limits::destinations`] is reached. It
    /// is also ignored if it is late: the report over this link has a higher sequence number.
    pub fn receive_update(
        &mut self,
        link: &P::Link,
        update: Update<P::Node, P::Cost>,
        expires_at: u64,
    )
        requires
            old(self).valid(),
        ensures
            old(self).turns_into(
                Event::ReceiveUpdate { link: *link, update, expires_at },
                *final(self),
            ),
    {
        self.turn(Event::ReceiveUpdate { link: copy(link), update, expires_at });
    }

    /// Takes in a [`Request`] that arrived over `link`. Returns the request to pass on, if
    /// there is one. It goes on over the selected route, or over another hop if it came from
    /// there.
    ///
    /// If the request is for this router, its sequence number goes up by one at most, however
    /// high the number asked for. The next [`advertise`](Self::advertise) tells the others.
    pub fn receive_request(&mut self, link: &P::Link, request: &Request<P::Node>) -> (pass_on: Option<
        OutgoingRequest<P::Node, P::Link>,
    >)
        requires
            old(self).valid(),
        ensures
            old(self).turns_into(
                Event::ReceiveRequest { link: *link, request: *request },
                *final(self),
            ),
            pass_on == old(self)@.passes_on(*link, *request),
    {
        proof {
            reveal(vstd::laws_eq::obeys_concrete_eq);
            copies_are_equal::<P>();
        }
        let mut next = copy(request);
        let hops = self.next_hops(&request.destination);
        let mut rest = hops.iter();
        let other = rest.find(
            |hop: &&Route<P::Link, P::Cost>| -> (r: bool)
                ensures
                    r == (hop.link != *link),
                { hop.link != *link },
        );
        proof {
            let seen = hops.len() - rest.remaining().len();
            let i = if other is Some { seen - 1 } else { seen };
            first_kept(hops@, |hop: Route<P::Link, P::Cost>| hop.link != link, i);
        }
        let pass_on = match (self.selected(&request.destination), other) {
            (Some(route), Some(other)) if self.has_link(link) && route.sequence < request.sequence
                && request.forwards > 0 => {
                next.forwards -= 1;
                let way = if route.link != *link { route } else { other };
                Some(OutgoingRequest { link: copy(&way.link), request: next })
            },
            _ => None,
        };
        self.turn(Event::ReceiveRequest { link: copy(link), request: copy(request) });
        pass_on
    }

    /// Drops all reports whose `expires_at` is `now` or earlier.
    pub fn expire(&mut self, now: u64)
        requires
            old(self).valid(),
        ensures
            old(self).turns_into(Event::Expire { now }, *final(self)),
    {
        self.turn(Event::Expire { now });
    }

    /// When the next report expires, also one that makes no route. `None`: there are no reports.
    pub fn next_expiry(&self) -> (r: Option<u64>)
        requires
            self.valid(),
        ensures
            r matches Some(time) ==> self@.expires(time),
            forall|time: u64| self@.expires(time) ==> r is Some && r.unwrap() <= time,
    {
        let nodes = self.known();
        let ghost all = nodes@.unref();
        let ghost mut n = 0;
        let mut first: Option<u64> = None;
        for node in it: nodes
            invariant
                self.valid(),
                it.seq().unref() == all,
                it.index() == n,
                forall|d: P::Node| #[trigger] all.contains(d) ==> self.tables@.contains_key(d),
                first matches Some(time) ==> self@.expires(time),
                forall|d: P::Node, time: u64|
                    all.take(n).contains(d) && #[trigger] self@.tables[d].expires(time)
                        ==> first is Some && first.unwrap() <= time,
        {
            proof {
                assert(all.take(n + 1) =~= all.take(n).push(*node));
                assert(all.contains(all[n]));
                n = n + 1;
            }
            assert(self@.tables.contains_key(*node));
            if let Some(table) = self.tables.get(node) {
                first = table.next_expiry(first);
            }
        }
        assert(all.take(n) =~= all);
        first
    }

    /// Returns the whole table for the neighbours. It also asks for a newer sequence number
    /// where a usable route is no hop only because this router once advertised a better distance.
    ///
    /// Call it often enough that the routes of the neighbours don't expire, and whenever
    /// something has changed that they should know soon. Not sending something is the same as
    /// losing it: always safe, but the neighbours learn it later.
    pub fn advertise(&mut self) -> (send: Advertisement<P::Node, P::Link, P::Cost>)
        requires
            old(self).valid(),
        ensures
            old(self).turns_into(Event::Advertise, *final(self)),
            forall|update: Update<P::Node, P::Cost>| #[trigger]
                send.updates@.contains(update) <==> old(self)@.sends(update),
            forall|request: OutgoingRequest<P::Node, P::Link>| #[trigger]
                send.requests@.contains(request) <==> old(self)@.asks(request),
    {
        let nodes = self.known();
        let ghost all = nodes@.unref();
        let ghost mut n = 0;
        let own = Distance { sequence: self.sequence, cost: copy(&self.zero) };
        let mut updates = Vec::new();
        updates.push(Update { destination: copy(&self.node), distance: Some(own) });
        let mut requests: Vec<OutgoingRequest<P::Node, P::Link>> = Vec::new();
        for node in it: nodes
            invariant
                self.valid(),
                it.seq().unref() == all,
                it.index() == n,
                forall|d: P::Node| #[trigger] all.contains(d) ==> self.tables@.contains_key(d),
                forall|u: Update<P::Node, P::Cost>| #[trigger]
                    updates@.contains(u) <==> self@.sends(u) && (u.destination == self.node
                        || all.take(n).contains(u.destination)),
                forall|r: OutgoingRequest<P::Node, P::Link>| #[trigger]
                    requests@.contains(r) <==> self@.asks(r) && all.take(n).contains(
                        r.request.destination,
                    ),
        {
            proof {
                assert(all.take(n + 1) =~= all.take(n).push(*node));
                assert(all.contains(all[n]));
                n = n + 1;
            }
            if let Some(table) = self.tables.get(node) {
                table.tell(node, self.limits.request_forwards, &mut updates, &mut requests);
            }
        }
        assert(all.take(n) =~= all);
        // From now on the router stands by what it sends.
        self.turn(Event::Advertise);
        Advertisement { updates, requests }
    }

    /// All routes that packets for this destination may take now. Using several of them at
    /// once, or changing between them, can't cause a loop.
    ///
    /// They are in no useful order. The selected route is one of them. Without a selected
    /// route there can still be hops, for the packets of this node. Neighbours are not offered
    /// them, but may send packets until they have heard of it.
    pub fn next_hops(&self, destination: &P::Node) -> (hops: &[Route<P::Link, P::Cost>])
        requires
            self.valid(),
        ensures
            hops@ == self@.table(*destination).hops,
            follows_policy::<P>(self@.table(*destination)),
    {
        assert(answered(self.policy, empty_table(), Map::empty()));
        match self.tables.get(destination) {
            Some(table) => &table.hops,
            None => &[],
        }
    }

    /// The route that the policy selected. It is what [`advertise`](Self::advertise) offers.
    pub fn selected(&self, destination: &P::Node) -> (route: Option<&Route<P::Link, P::Cost>>)
        requires
            self.valid(),
        ensures
            match route {
                Some(route) => self@.table(*destination).selected == Some(*route)
                    && self@.table(*destination).hops.contains(*route),
                None => self@.table(*destination).selected is None,
            },
    {
        self.tables.get(destination)?.selected.as_ref()
    }

    /// The best distance that this router ever advertised for this destination, `None` for the
    /// router itself. Only reports that beat it and the present offer make
    /// [`next_hops`](Self::next_hops).
    pub fn best_advertised(&self, destination: &P::Node) -> (best: Option<&Distance<P::Cost>>)
        requires
            self.valid(),
        ensures
            match best {
                Some(best) => self@.table(*destination).best_advertised == Some(*best),
                None => self@.table(*destination).best_advertised is None,
            },
    {
        self.tables.get(destination)?.best_advertised.as_ref()
    }

    /// All destinations that the router remembers: those with a report, and those that it ever
    /// advertised. The router itself is not among them.
    pub fn destinations(&self) -> (all: Vec<&P::Node>)
        requires
            self.valid(),
        ensures
            all.len() == self@.tables.len(),
            forall|d: P::Node| #[trigger]
                self@.tables.contains_key(d) <==> all@.unref().contains(d),
    {
        self.known()
    }

    /// This router's own name as a destination.
    pub fn node(&self) -> (node: &P::Node)
        ensures
            *node == self@.node,
    {
        &self.node
    }

    /// This router's own sequence number. It only goes up.
    pub fn sequence(&self) -> (sequence: u64)
        ensures
            sequence == self@.sequence,
    {
        self.sequence
    }

    /// Whether the router has this link. Refuse packets that arrive over any other.
    pub fn has_link(&self, link: &P::Link) -> (has: bool)
        requires
            self.valid(),
        ensures
            has == self@.links.contains(*link),
    {
        proof {
            reveal(vstd::laws_eq::obeys_concrete_eq);
        }
        self.links.contains(link)
    }

    pub fn policy(&self) -> (policy: &P)
        ensures
            *policy == self.spec_policy(),
    {
        &self.policy
    }

    /// Changes the policy. Call [`reevaluate`](Self::reevaluate) afterwards if its answers
    /// may be different now. Until then each destination keeps the old ones, or gets new ones
    /// when something about it changes. Both are safe.
    pub fn policy_mut(&mut self) -> (policy: &mut P)
        requires
            old(self).valid(),
        ensures
            *policy == old(self).spec_policy(),
            *final(policy) == final(self).spec_policy(),
            final(self).valid(),
            final(self)@ == old(self)@,
    {
        &mut self.policy
    }

    /// The names of all tables.
    fn known(&self) -> (all: Vec<&P::Node>)
        requires
            self.valid(),
        ensures
            all.len() == self.tables@.len(),
            all@.unref().no_duplicates(),
            forall|d: P::Node| #[trigger]
                self.tables@.contains_key(d) <==> all@.unref().contains(d),
    {
        let keys = self.tables.keys();
        let ghost nodes = keys.remaining().unref();
        assert(forall|d: P::Node| #[trigger] self.tables@.contains_key(d) <==> nodes.contains(d));
        keys.collect()
    }

    #[verifier::loop_isolation(false)]
    /// Takes in an event: first the part about the router itself, and then each table.
    fn turn(&mut self, event: Event<P::Node, P::Link, P::Cost>)
        requires
            old(self).valid(),
        ensures
            old(self).turns_into(event, *final(self)),
    {
        proof {
            reveal(vstd::laws_eq::obeys_concrete_eq);
            reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
            reveal(vstd::laws_cmp::obeys_cmp_ord);
        }
        // The destinations that the event is about.
        let mut nodes: Vec<P::Node> = Vec::new();
        match &event {
            Event::AddLink { link } => if !self.has_link(link) {
                self.links.push(copy(link));
            },
            Event::ReceiveRequest { link, request } => if self.has_link(link)
                && request.destination == self.node && request.sequence > self.sequence {
                self.sequence += 1;
            },
            Event::ReceiveUpdate { link, update, .. } => {
                let node = &update.destination;
                let known = self.tables.contains_key(node);
                let has_room = update.distance.is_some() && self.tables.len()
                    < self.limits.destinations;
                if self.has_link(link) && *node != self.node && (known || has_room) {
                    if !known {
                        self.tables.insert(copy(node), Destination::new());
                    }
                    nodes.push(copy(node));
                }
            },
            _ => {
                let known = self.known();
                let ghost all = known@.unref();
                for node in it: known
                    invariant
                        it.seq().unref() == all,
                        nodes@ =~= all.take(it.index()),
                {
                    nodes.push(copy(node));
                }
                assert(nodes@ =~= all);
            },
        }
        if let Event::RemoveLink { link } = &event {
            let mut links = Vec::new();
            core::mem::swap(&mut links, &mut self.links);
            self.links = filtered(
                links,
                &|l: &P::Link| -> (r: bool)
                    ensures
                        r == (*l != *link),
                    { *l != *link },
            );
        }
        let ghost before = old(self)@;
        let ghost (middle, all) = (*self, nodes@);
        let ghost mut n = 0;
        assert(self@.links =~= before.next_links(event));
        assert(answered(self.policy, empty_table(), Map::empty()));
        for node in it: nodes
            invariant
                it.seq() == all,
                it.index() == n,
                all.no_duplicates(),
                forall|d: P::Node| #[trigger] all.contains(d) <==> before.touches(event, d),
                *self == (Router { tables: self.tables, policy: self.policy, ..middle }),
                btree_map_inv(&self.tables),
                only_selected(old(self).policy, self.policy),
                n == 0 || event is Advertise ==> self.policy == old(self).policy,
                forall|d: P::Node| #[trigger]
                    self.tables@.contains_key(d) ==> middle.tables@.contains_key(d)
                        && self.tables@[d].ok(),
                forall|d: P::Node|
                    if all.take(n).contains(d) {
                        &&& table_step(
                            d,
                            before.table(d),
                            event,
                            #[trigger] self@.table(d),
                            choices(old(self).policy),
                        )
                        &&& self.tables@.contains_key(d) <==> self@.table(d).is_remembered()
                    } else {
                        &&& self.tables@.contains_key(d) == middle.tables@.contains_key(d)
                        &&& self@.table(d) == before.table(d)
                    },
        {
            assert(all.take(n + 1) =~= all.take(n).push(node));
            assert(all.contains(all[n]));
            let ghost last = *self;
            if let Some(table) = self.tables.get_mut(&node) {
                table.turn(&node, &event, &mut self.policy);
                if !table.is_remembered() {
                    self.tables.remove(&node);
                }
            }
            proof {
                assert(before.table(node) == last@.table(node));
                assert forall|d: P::Node| d != node implies #[trigger] self@.table(d) == last@.table(
                    d,
                ) by {
                    assert(self.tables@.contains_key(d) == last.tables@.contains_key(d));
                }
                n = n + 1;
            }
        }
        assert(all.take(n) =~= all);
        assert(step(before, event, self@, choices(old(self).policy)));
    }
}

} // verus!
