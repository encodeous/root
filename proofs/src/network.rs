//! Many routers whose updates may be lost, repeated and overtaken by others.
use root::model::*;
use root::{Distance, Update};
use vstd::prelude::*;

verus! {

/// One end of a link. Each router names its own end.
pub struct End<N, L> {
    pub node: N,
    pub link: L,
}

/// Where the other end of each link is. It never changes, so a link that is connected anew
/// to something else needs a new name.
pub type Wiring<N, L> = spec_fn(End<N, L>) -> End<N, L>;

/// A distance that a router advertised over a link.
pub struct Sent<N, L, C> {
    pub from: End<N, L>,
    pub destination: N,
    pub distance: Distance<C>,
}

#[verifier::reject_recursive_types(N)]
#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(C)]
pub struct Network<N, L, C> {
    pub routers: Map<N, State<N, L, C>>,
    /// Everything that was ever advertised. It may still arrive, also more than once.
    pub sent: ISet<Sent<N, L, C>>,
    /// All ends that a router ever added.
    pub used: ISet<End<N, L>>,
    /// The ends that a router used before it last started. They are never used again.
    pub retired: ISet<End<N, L>>,
}

pub enum Action<N, L, C> {
    /// A router starts, or starts again and remembers nothing. Any sequence number will do.
    Start { router: State<N, L, C> },
    Turn { node: N, event: Event<N, L, C> },
}

pub open spec fn empty_network<N, L, C>() -> Network<N, L, C> {
    Network {
        routers: Map::empty(),
        sent: ISet::empty(),
        used: ISet::empty(),
        retired: ISet::empty(),
    }
}

/// The caller hands over only distances that the router at the other end of this link sent.
/// Withdrawals and requests may come from anywhere: they can't cause a loop.
pub open spec fn genuine<N, L, C>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    node: N,
    event: Event<N, L, C>,
) -> bool {
    event matches Event::ReceiveUpdate { link, update, .. } ==> (update.distance matches Some(
        distance,
    ) ==> network.sent.contains(
        Sent {
            from: wiring(End { node, link }),
            destination: update.destination,
            distance,
        },
    ))
}

/// The caller gives a link a new name after a restart, at both ends.
pub open spec fn fresh<N, L, C>(
    network: Network<N, L, C>,
    node: N,
    event: Event<N, L, C>,
) -> bool {
    event matches Event::AddLink { link } ==> !network.retired.contains(End { node, link })
}

pub open spec fn leaves<N, L, C: Ord>(
    router: State<N, L, C>,
    event: Event<N, L, C>,
    sent: Sent<N, L, C>,
) -> bool {
    &&& event is Advertise
    &&& sent.from.node == router.node && router.links.contains(sent.from.link)
    &&& router.sends(Update { destination: sent.destination, distance: Some(sent.distance) })
}

/// The router takes its place without memory. All ends that it used before retire.
pub open spec fn with_start<N, L, C>(
    before: Network<N, L, C>,
    router: State<N, L, C>,
) -> Network<N, L, C> {
    Network {
        routers: before.routers.insert(router.node, router),
        retired: ISet::new(|end: End<N, L>|
            before.retired.contains(end) || (end.node == router.node && before.used.contains(end))),
        ..before
    }
}

/// The new state of the router is in place before anything leaves.
pub open spec fn with_turn<N, L, C: Ord>(
    before: Network<N, L, C>,
    node: N,
    event: Event<N, L, C>,
    router: State<N, L, C>,
) -> Network<N, L, C> {
    Network {
        routers: before.routers.insert(node, router),
        sent: ISet::new(|sent: Sent<N, L, C>|
            before.sent.contains(sent) || leaves(before.routers[node], event, sent)),
        used: ISet::new(|end: End<N, L>|
            before.used.contains(end) || (end.node == node && event == Event::<N, L, C>::AddLink {
                link: end.link,
            })),
        ..before
    }
}

/// A policy may select any route that is selectable, or none.
pub open spec fn any_choice<N, L, C: Ord>() -> spec_fn(N, Table<L, C>, Table<L, C>) -> bool {
    |destination, before, after| is_consistent(after)
}

pub open spec fn is_consistent<L, C: Ord>(table: Table<L, C>) -> bool {
    exists|answers: Answers<L, C>| #[trigger] table.consistent(answers)
}

pub open spec fn acts<N, L, C: Ord>(
    before: Network<N, L, C>,
    wiring: Wiring<N, L>,
    action: Action<N, L, C>,
    after: Network<N, L, C>,
) -> bool {
    match action {
        Action::Start { router } => {
            &&& router == started::<N, L, C>(router.node, router.zero, router.sequence, router.limits)
            &&& after == with_start(before, router)
        },
        Action::Turn { node, event } => {
            &&& before.routers.contains_key(node)
            &&& genuine(before, wiring, node, event)
            &&& fresh(before, node, event)
            &&& step(before.routers[node], event, after.routers[node], any_choice())
            &&& after == with_turn(before, node, event, after.routers[node])
        },
    }
}

pub open spec fn next<N, L, C: Ord>(
    before: Network<N, L, C>,
    wiring: Wiring<N, L>,
    after: Network<N, L, C>,
) -> bool {
    exists|action: Action<N, L, C>| #[trigger] acts(before, wiring, action, after)
}

/// A network from its beginning, one action after the other.
pub open spec fn is_run<N, L, C: Ord>(wiring: Wiring<N, L>, run: Seq<Network<N, L, C>>) -> bool {
    &&& run.len() > 0 && run[0] == empty_network::<N, L, C>()
    &&& forall|i: int| 0 <= i < run.len() - 1 ==> next(#[trigger] run[i], wiring, run[i + 1])
}

/// The router at the other end takes packets that arrive over this link.
pub open spec fn admitted<N, L, C>(network: Network<N, L, C>, end: End<N, L>) -> bool {
    network.routers.contains_key(end.node) && network.routers[end.node].links.contains(end.link)
}

/// A packet for this destination can go over this link now: the router lists it as a hop,
/// and the other end takes it.
pub open spec fn transfer<N, L, C: Ord>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    destination: N,
    end: End<N, L>,
) -> bool {
    &&& network.routers.contains_key(end.node)
    &&& destination != end.node
    &&& exists|i: int| 0 <= i < network.routers[end.node].table(destination).hops.len()
        && (#[trigger] network.routers[end.node].table(destination).hops[i]).link == end.link
    &&& admitted(network, wiring(end))
}

/// Links that packets for one destination can go over at the same moment, one after the
/// other. Each router may use any of its hops.
pub open spec fn walk<N, L, C: Ord>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    destination: N,
    path: Seq<End<N, L>>,
) -> bool {
    forall|i: int| 0 <= i < path.len() ==> {
        &&& transfer(network, wiring, destination, #[trigger] path[i])
        &&& i > 0 ==> wiring(path[i - 1]).node == path[i].node
    }
}

/// No walk comes back to where it began.
pub open spec fn acyclic<N, L, C: Ord>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    destination: N,
) -> bool {
    forall|path: Seq<End<N, L>>| path.len() > 0 && #[trigger]
        walk(network, wiring, destination, path) ==> wiring(path.last()).node != path[0].node
}

} // verus!
