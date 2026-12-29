//! How to prove things about a policy of your own. Only the public items of `root` and
//! `root_proofs` are used here.
//!
//!     cargo verus verify --package root-proofs --example own_policy
#[cfg(verus_keep_ghost)]
use root::{model::*, Advertisement};
use root::{Limits, Policy, Route, Router};
#[cfg(verus_keep_ghost)]
use root_proofs::{loop_free::*, network::*, recovery::*};
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::*, laws_eq::*};
use vstd::prelude::*;

verus! {

/// The cheapest path, but the current one stays until another is cheaper by more than `gain`.
/// Links are named by their place in the list of weights.
pub struct Steady {
    pub weights: Vec<u64>,
    pub gain: u64,
}

pub open spec fn sum(weights: Seq<u64>, link: usize, cost: u64) -> Option<u64> {
    if link < weights.len() && cost + weights[link as int] <= u64::MAX {
        Some((cost + weights[link as int]) as u64)
    } else {
        None
    }
}

// Say in `ensures` what the policy does. The proofs below go by that alone.
impl Policy for Steady {
    type Node = u32;

    type Link = usize;

    type Cost = u64;

    fn zero(&self) -> u64 {
        0
    }

    fn extend(&self, link: &usize, cost: &u64) -> (total: Option<u64>)
        ensures
            total == sum(self.weights@, *link, *cost),
    {
        if *link < self.weights.len() {
            cost.checked_add(self.weights[*link])
        } else {
            None
        }
    }

    fn select(
        &mut self,
        _destination: &u32,
        current: Option<usize>,
        routes: &[Route<usize, u64>],
    ) -> (choice: Option<usize>)
        ensures
            *final(self) == *old(self),
            routes@.len() > 0 ==> (choice matches Some(new) && new < routes@.len() && (
            current matches Some(old) ==> old < routes@.len() ==> routes@[new as int].cost
                <= routes@[old as int].cost)),
    {
        if routes.is_empty() {
            return None;
        }
        let mut best = 0;
        for i in 0..routes.len()
            invariant
                *self == *old(self),
                best < routes@.len(),
                forall|j: int| 0 <= j < i ==> routes@[best as int].cost <= (#[trigger] routes@[j]).cost,
        {
            if routes[i].cost < routes[best].cost {
                best = i;
            }
        }
        match current {
            Some(old) if old < routes.len() && routes[old].cost <= routes[best].cost.saturating_add(
                self.gain,
            ) => Some(old),
            _ => Some(best),
        }
    }
}

// 1. The types keep the promises that `Router::new` asks for.

proof fn my_types_are_lawful()
    ensures
        lawful_types::<Steady>(),
{
    broadcast use {group_laws_cmp, group_laws_eq};

}

fn a_router(weights: Vec<u64>) -> (router: Router<Steady>)
    ensures
        router.valid(),
        router.spec_policy().weights == weights,
{
    proof {
        my_types_are_lawful();
    }
    let limits = Limits { destinations: 100, request_forwards: 100 };
    let mut router = Router::new(7, 0, Steady { weights, gain: 5 }, limits);
    router.add_link(0);
    router
}

// 2. The policy is steady.

pub open spec fn my_extend(policy: Steady) -> spec_fn(usize, u64) -> Option<u64> {
    |link: usize, cost: u64| sum(policy.weights@, link, cost)
}

proof fn my_policy_is_steady(policy: Steady)
    ensures
        steady(choices(policy), my_extend(policy)),
{
    let kept = |p: Steady| p == policy;
    assert(is_steady(kept, my_extend(policy)));
    a_steady_policy_chooses_steadily(policy, kept, my_extend(policy));
}

// 3. A link is usable if it costs something and the sums can't overflow.

/// The policy of each node. All of them are of the same kind here, but that need not be so.
#[cfg(verus_keep_ghost)]
type Mine = spec_fn(u32) -> Steady;

#[verifier::prophetic]
spec fn policies(mine: Mine) -> Policies<u32, usize, u64> {
    |node: u32| choices(mine(node))
}

spec fn extends(mine: Mine) -> Extends<u32, usize, u64> {
    |end: End<u32, usize>, cost: u64| my_extend(mine(end.node))(end.link, cost)
}

/// No link of any node costs more than this.
spec fn at_most(mine: Mine, most: nat) -> bool {
    forall|node: u32, link: int|
        0 <= link < mine(node).weights@.len() ==> #[trigger] mine(node).weights@[link] <= most
}

proof fn sums_are_small(
    network: Network<u32, usize, u64>,
    wiring: Wiring<u32, usize>,
    mine: Mine,
    most: nat,
    destination: u32,
    node: u32,
    links: nat,
    cost: u64,
)
    requires
        at_most(mine, most),
        network.routers[destination].zero == 0,
        adds_up(network, wiring, extends(mine), destination, node, links, cost),
    ensures
        cost <= links * most,
    decreases links,
{
    if node == destination && cost == 0 {
        assert(links * most >= 0) by (nonlinear_arith);
    } else {
        let less = (links - 1) as nat;
        let (link, before) = choose|link: usize, before: u64|
            network.routers[node].links.contains(link) && adds_up(
                network,
                wiring,
                extends(mine),
                destination,
                wiring(End { node, link }).node,
                less,
                before,
            ) && #[trigger] extends(mine)(End { node, link }, before) == Some(cost);
        let next = wiring(End { node, link }).node;
        sums_are_small(network, wiring, mine, most, destination, next, less, before);
        assert(mine(node).weights@[link as int] <= most);
        assert(links * most == less * most + most) by (nonlinear_arith)
            requires
                links == less + 1,
        ;
    }
}

proof fn my_links_are_usable(
    network: Network<u32, usize, u64>,
    wiring: Wiring<u32, usize>,
    mine: Mine,
    most: nat,
    destination: u32,
    end: End<u32, usize>,
)
    requires
        at_most(mine, most),
        network.routers[destination].zero == 0,
        network.routers.len() * most + most <= u64::MAX,
        network.routers[end.node].links.contains(end.link),
        end.link < mine(end.node).weights@.len(),
        mine(end.node).weights@[end.link as int] > 0,
    ensures
        usable(network, wiring, extends(mine), destination, end),
{
    let next = wiring(end).node;
    let links = network.routers.len();
    assert forall|cost: u64| #[trigger]
        adds_up(network, wiring, extends(mine), destination, next, links, cost) implies (extends(
        mine,
    )(end, cost) matches Some(sum) && less(cost, sum)) by {
        sums_are_small(network, wiring, mine, most, destination, next, links, cost);
        assert(mine(end.node).weights@[end.link as int] <= most);
    }
}

// 4. What a real router does is a turn in the network that the results are about.

#[cfg(verus_keep_ghost)]
fn advertise(
    router: &mut Router<Steady>,
    Ghost(network): Ghost<Network<u32, usize, u64>>,
    Ghost(wiring): Ghost<Wiring<u32, usize>>,
    Ghost(mine): Ghost<Mine>,
) -> (send: Advertisement<u32, usize, u64>)
    requires
        old(router).valid(),
        network.routers.contains_key(old(router)@.node),
        network.routers[old(router)@.node] == old(router)@,
        only_selected(mine(old(router)@.node), old(router).spec_policy()),
    ensures
        final(router).valid(),
        only_selected(mine(old(router)@.node), final(router).spec_policy()),
        ({
            let (node, event) = (old(router)@.node, Event::Advertise);
            let after = with_turn(network, node, event, final(router)@);
            takes_turn(wiring, policies(mine), network, Turn { node, event }, after)
        }),
{
    let ghost before = *router;
    let send = router.advertise();
    proof {
        let first = mine(before@.node);
        let event = Event::Advertise;
        a_call_is_a_turn(network, wiring, policies(mine), first, before, event, *router);
    }
    send
}

// 5. The results, for every network of nodes with this policy.

/// Nothing is asked of the policy here, and little of the outside: `is_run` allows loss, delay,
/// repetition and restarts.
proof fn my_packets_make_no_loops(
    wiring: Wiring<u32, usize>,
    run: Seq<Network<u32, usize, u64>>,
    moment: int,
    destination: u32,
)
    requires
        is_run(wiring, run),
        0 <= moment < run.len(),
    ensures
        acyclic(run[moment], wiring, destination),
{
    broadcast use group_laws_cmp;

    loop_free(wiring, run, moment, destination);
}

/// The rest of the conditions is about the outside: see [`recovery`].
proof fn my_network_recovers(
    wiring: Wiring<u32, usize>,
    mine: Mine,
    destination: u32,
    history: Seq<Network<u32, usize, u64>>,
    moments: Seq<Network<u32, usize, u64>>,
    moment: int,
    node: u32,
    links: nat,
)
    requires
        stands_still(wiring, policies(mine), destination, history, moments),
        number_is_kept(history, destination),
        moments[0].routers[destination].sequence + moments.len() <= u64::MAX,
        limits_suffice(moments[0]),
        has_path(moments[0], wiring, extends(mine), destination, node, links),
        moments[0].routers.len() * (moments[0].routers.len() + 2) <= moment < moments.len(),
    ensures
        arrives(
            moments[moment],
            wiring,
            destination,
            node,
            (moments[0].routers.len() - 1) as nat,
        ),
{
    broadcast use group_laws_cmp;

    assert forall|n: u32| #[trigger] moments[0].routers.contains_key(n) implies steady(
        policies(mine)(n),
        extend_at(extends(mine), n),
    ) by {
        my_policy_is_steady(mine(n));
        assert(extend_at(extends(mine), n) =~= my_extend(mine(n)));
    }
    recovery(
        wiring,
        policies(mine),
        extends(mine),
        destination,
        history,
        moments,
        moment,
        moments[moment],
        node,
        links,
    );
}

} // verus!

fn main() {
    // An ordinary program can use the same policy.
    let mut router = a_router(vec![3]);
    let send = router.advertise();
    println!("The router says {:?}", send.updates);
}
