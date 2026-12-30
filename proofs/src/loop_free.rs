//! Packets can't go in a circle, at any moment of any run.
//!
//! Each router keeps the best distance that it ever advertised. A hop needs a report that
//! beats it. The neighbour once advertised that report, so the neighbour's best is at least
//! as good. So the best distances improve strictly along each hop.
use crate::network::*;
use crate::order::*;
use root::model::*;
use root::{Distance, Policy, Router, Update};
use vstd::laws_cmp::obeys_cmp;
use vstd::prelude::*;

verus! {

/// The best distance that a router ever advertised for a destination, or could advertise
/// next for itself.
pub(crate) open spec fn promise<N, L, C: Ord>(router: State<N, L, C>, destination: N) -> Option<
    Distance<C>,
> {
    if destination == router.node {
        Some(router.own_distance())
    } else {
        router.table(destination).best_advertised
    }
}

/// What holds after every action.
pub(crate) open spec fn holds<N, L, C: Ord>(network: Network<N, L, C>, wiring: Wiring<N, L>) -> bool {
    // Each router's hops are safe.
    &&& forall|n: N| #[trigger] network.routers.contains_key(n) ==> network.routers[n].node == n
        && forall|d: N| is_consistent(#[trigger] network.routers[n].table(d))
    // Links in use have no retired names.
    &&& forall|n: N, l: L| #[trigger] network.routers.contains_key(n)
        && #[trigger] network.routers[n].links.contains(l) ==> network.used.contains(
        End { node: n, link: l },
    ) && !network.retired.contains(End { node: n, link: l })
    // Each report was sent from the other end.
    &&& forall|n: N, d: N, l: L| #[trigger] network.routers.contains_key(n)
        && #[trigger] network.routers[n].table(d).reports.contains_key(l) ==> network.sent.contains(
        Sent {
            from: wiring(End { node: n, link: l }),
            destination: d,
            distance: network.routers[n].table(d).reports[l].distance,
        },
    )
    // Whatever a router sent since it started, it still stands by.
    &&& forall|m: Sent<N, L, C>| #[trigger] network.sent.contains(m) ==> network.used.contains(m.from)
        && (network.retired.contains(m.from) || (network.routers.contains_key(m.from.node)
        && covers(promise(network.routers[m.from.node], m.destination), m.distance)))
}

/// The hops of all tables stay safe.
proof fn tables_stay_consistent<N, L, C: Ord>(
    before: State<N, L, C>,
    event: Event<N, L, C>,
    after: State<N, L, C>,
)
    requires
        obeys_cmp::<C>(),
        step(before, event, after, any_choice()),
        forall|d: N| is_consistent(#[trigger] before.table(d)),
    ensures
        forall|d: N| is_consistent(#[trigger] after.table(d)),
{
    assert(empty_table::<L, C>().consistent(Map::empty()));
    assert forall|d: N| is_consistent(#[trigger] after.table(d)) by {
        let old = before.table(d);
        if after.tables.contains_key(d) && before.touches(event, d) && !old.reconsiders(event) {
            let answers = choose|answers: Answers<L, C>| #[trigger] old.consistent(answers);
            advertising_keeps_hops(old, answers);
            assert(after.table(d).consistent(answers));
        }
    }
}

/// A promise only gets better.
proof fn promise_is_kept<N, L, C: Ord>(
    before: State<N, L, C>,
    event: Event<N, L, C>,
    after: State<N, L, C>,
    d: N,
    sent: Distance<C>,
)
    requires
        obeys_cmp::<C>(),
        step(before, event, after, any_choice()),
        covers(promise(before, d), sent),
    ensures
        covers(promise(after, d), sent),
{
    distance_order::<C>();
    if d != before.node {
        assert(before.tables.contains_key(d));
        assert(after.tables.contains_key(d));
    }
}

/// The promise covers an offer as soon as it leaves.
proof fn promise_covers_offer<N, L, C: Ord>(
    before: State<N, L, C>,
    after: State<N, L, C>,
    d: N,
    distance: Distance<C>,
)
    requires
        obeys_cmp::<C>(),
        step(before, Event::Advertise, after, any_choice()),
        before.sends(Update { destination: d, distance: Some(distance) }),
    ensures
        covers(promise(after, d), distance),
{
    distance_order::<C>();
    if d != before.node {
        assert(after.tables.contains_key(d));
    }
}

pub(crate) proof fn action_keeps_it<N, L, C: Ord>(
    before: Network<N, L, C>,
    wiring: Wiring<N, L>,
    action: Action<N, L, C>,
    after: Network<N, L, C>,
)
    requires
        obeys_cmp::<C>(),
        holds(before, wiring),
        acts(before, wiring, action, after),
    ensures
        holds(after, wiring),
{
    match action {
        Action::Start { router } => {
            assert(empty_table::<L, C>().consistent(Map::empty()));
            assert forall|m: Sent<N, L, C>| #[trigger] after.sent.contains(m) implies
                after.used.contains(m.from) && (after.retired.contains(m.from)
                || (after.routers.contains_key(m.from.node) && covers(
                promise(after.routers[m.from.node], m.destination),
                m.distance,
            ))) by {
                assert(before.sent.contains(m));
            }
        },
        Action::Turn { node, event } => {
            let old = before.routers[node];
            let new = after.routers[node];
            tables_stay_consistent(old, event, new);
            assert(before.routers.contains_key(node));
            assert forall|n: N, d: N, l: L| #[trigger] after.routers.contains_key(n)
                && #[trigger] after.routers[n].table(d).reports.contains_key(l) implies
                after.sent.contains(
                Sent {
                    from: wiring(End { node: n, link: l }),
                    destination: d,
                    distance: after.routers[n].table(d).reports[l].distance,
                },
            ) by {
                assert(before.routers.contains_key(n));
                if n == node {
                    assert(new.tables.contains_key(d));
                    if old.table(d).reports.contains_key(l) {
                    }
                }
            }
            assert forall|m: Sent<N, L, C>| #[trigger] after.sent.contains(m) implies
                after.used.contains(m.from) && (after.retired.contains(m.from)
                || (after.routers.contains_key(m.from.node) && covers(
                promise(after.routers[m.from.node], m.destination),
                m.distance,
            ))) by {
                if before.sent.contains(m) {
                    if m.from.node == node && !before.retired.contains(m.from) {
                        promise_is_kept(old, event, new, m.destination, m.distance);
                    }
                } else {
                    promise_covers_offer(old, new, m.destination, m.distance);
                }
            }
        },
    }
}

proof fn run_keeps_it<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    run: Seq<Network<N, L, C>>,
    i: int,
)
    requires
        obeys_cmp::<C>(),
        is_run(wiring, run),
        0 <= i < run.len(),
    ensures
        holds(run[i], wiring),
    decreases i,
{
    if i > 0 {
        run_keeps_it(wiring, run, i - 1);
        assert(next(run[i - 1], wiring, run[i - 1 + 1]));
        let action = choose|action: Action<N, L, C>| #[trigger]
            acts(run[i - 1], wiring, action, run[i]);
        action_keeps_it(run[i - 1], wiring, action, run[i]);
    }
}

/// The promise at the other end is strictly better than the one here.
pub(crate) proof fn hop_improves<N, L, C: Ord>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    d: N,
    end: End<N, L>,
)
    requires
        obeys_cmp::<C>(),
        holds(network, wiring),
        transfer(network, wiring, d, end),
    ensures
        promise(network.routers[wiring(end).node], d) matches Some(there) && beats(
            there,
            promise(network.routers[end.node], d),
        ),
{
    distance_order::<C>();
    let here = network.routers[end.node];
    let table = here.table(d);
    let i = choose|i: int| 0 <= i < table.hops.len() && (#[trigger] table.hops[i]).link == end.link;
    let hop = table.hops[i];
    assert(here.tables.contains_key(d));
    let answers = choose|answers: Answers<L, C>| #[trigger] table.consistent(answers);
    assert(table.hops.contains(hop));
    assert(table.safe(answers, hop));
    assert(table.reports.contains_key(end.link));
    let sent = Sent { from: wiring(end), destination: d, distance: reported(hop) };
    assert(end == End { node: end.node, link: end.link });
    assert(network.sent.contains(sent));
    let there = network.routers[wiring(end).node];
    assert(there.links.contains(wiring(end).link));
    assert(!network.retired.contains(End { node: wiring(end).node, link: wiring(end).link }));
}

proof fn walk_improves<N, L, C: Ord>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    d: N,
    path: Seq<End<N, L>>,
    i: int,
)
    requires
        obeys_cmp::<C>(),
        holds(network, wiring),
        walk(network, wiring, d, path),
        0 <= i < path.len(),
    ensures
        promise(network.routers[wiring(path[i]).node], d) matches Some(there) && beats(
            there,
            promise(network.routers[path[0].node], d),
        ),
    decreases i,
{
    distance_order::<C>();
    hop_improves(network, wiring, d, path[i]);
    if i > 0 {
        walk_improves(network, wiring, d, path, i - 1);
    }
}

/// A new router is the start of a router in the network. The condition is what [`Router::new`]
/// ensures.
pub proof fn a_new_router_is_a_start<P: Policy>(
    network: Network<P::Node, P::Link, P::Cost>,
    wiring: Wiring<P::Node, P::Link>,
    router: Router<P>,
)
    requires
        router@ == started::<P::Node, P::Link, P::Cost>(
            router@.node,
            router@.zero,
            router@.sequence,
            router@.limits,
        ),
    ensures
        next(network, wiring, with_start(network, router@)),
{
    let action = Action::Start { router: router@ };
    assert(acts(network, wiring, action, with_start(network, router@)));
}

/// The contract of the code is an action of the network. So every network of routers whose
/// callers deliver only what was sent, and use new link names after a restart, is a run.
pub proof fn a_call_is_an_action<P: Policy>(
    network: Network<P::Node, P::Link, P::Cost>,
    wiring: Wiring<P::Node, P::Link>,
    before: Router<P>,
    event: Event<P::Node, P::Link, P::Cost>,
    after: Router<P>,
)
    requires
        network.routers.contains_key(before@.node),
        network.routers[before@.node] == before@,
        before.turns_into(event, after),
        genuine(network, wiring, before@.node, event),
        fresh(network, before@.node, event),
    ensures
        next(network, wiring, with_turn(network, before@.node, event, after@)),
{
    let node = before@.node;
    assert(step(before@, event, after@, any_choice()));
    assert(acts(network, wiring, Action::Turn { node, event }, with_turn(network, node, event, after@)));
}

/// The main result. At every moment of every run, for every destination, packets that
/// follow any hops of any routers can't come back to where they were. Routers may start
/// again without their memory, updates may be lost, repeated, delayed and overtaken, and
/// each router may have a different policy.
///
/// It is about one moment. While routes change, a packet on its way can meet a router again.
pub proof fn loop_free<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    run: Seq<Network<N, L, C>>,
    moment: int,
    destination: N,
)
    requires
        obeys_cmp::<C>(),
        is_run(wiring, run),
        0 <= moment < run.len(),
    ensures
        acyclic(run[moment], wiring, destination),
{
    let network = run[moment];
    run_keeps_it(wiring, run, moment);
    distance_order::<C>();
    assert forall|path: Seq<End<N, L>>| path.len() > 0 && #[trigger]
        walk(network, wiring, destination, path) implies wiring(path.last()).node
        != path[0].node by {
        walk_improves(network, wiring, destination, path, path.len() - 1);
    }
}

} // verus!
