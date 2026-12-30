//! Small cases. They show that the conditions of the results can be met, and where the line
//! between safe and unsafe runs.
use crate::loop_free::loop_free;
use crate::network::*;
use root::model::*;
use root::{Distance, Limits, OutgoingRequest, Policy, Request, Route, Router, Update};
use vstd::laws_cmp::*;
use vstd::laws_eq::*;
use vstd::prelude::*;

verus! {

// The caller's types.

/// Every link costs 2.
struct Two;

impl Policy for Two {
    type Node = u32;

    type Link = u32;

    type Cost = u64;

    fn zero(&self) -> u64 {
        0
    }

    fn extend(&self, link: &u32, cost: &u64) -> Option<u64> {
        cost.checked_add(2)
    }

    fn select(
        &mut self,
        destination: &u32,
        current: Option<usize>,
        routes: &[Route<u32, u64>],
    ) -> Option<usize> {
        current
    }
}

/// Numbers meet the only assumption of the proofs.
proof fn numbers_are_lawful()
    ensures
        lawful_types::<Two>(),
{
    broadcast use {group_laws_cmp, group_laws_eq};

}

/// Costs can be compared by a number and then by the count of links.
proof fn pairs_are_in_order()
    ensures
        obeys_cmp::<(u64, u64)>(),
        better(
            Distance { sequence: 0, cost: (5u64, 1u64) },
            Distance { sequence: 0, cost: (5u64, 2u64) },
        ),
{
    broadcast use {group_laws_cmp, group_laws_eq};

}

fn a_router_can_be_made() {
    proof {
        numbers_are_lawful();
    }
    let limits = Limits { destinations: 10, request_forwards: 10 };
    let mut router = Router::new(1, 0, Two, limits);
    router.add_link(12);
    let distance = Some(Distance { sequence: 0, cost: 5 });
    router.receive_update(&12, Update { destination: 3, distance }, 100);
    let hops = router.next_hops(&3);
    let send = router.advertise();
    assert(send.updates@.contains(
        Update { destination: 1, distance: Some(router@.own_distance()) },
    ));
}

// One router.

spec fn at(cost: u64) -> Distance<u64> {
    Distance { sequence: 7, cost }
}

pub open spec fn report(distance: Distance<u64>) -> Report<u64> {
    Report { distance, expires_at: 100 }
}

pub open spec fn route(link: int, from: Distance<u64>, cost: u64) -> Route<int, u64> {
    Route { link, sequence: from.sequence, reported: from.cost, cost }
}

/// Link 2 adds 2 to a report of 8, link 3 adds 100 to a report of 3, and link 4 adds 1.
spec fn three_links(best: Option<Distance<u64>>, fourth: Distance<u64>) -> Table<int, u64> {
    Table {
        reports: map![2int => report(at(8)), 3int => report(at(3)), 4int => report(fourth)],
        best_advertised: best,
        selected: Some(route(2, at(8), 10)),
        hops: Seq::empty(),
        blocked: Seq::empty(),
    }
}

spec fn three_answers(fourth: Distance<u64>) -> Answers<int, u64> {
    map![2int => Some(10u64), 3int => Some(103u64), 4int => Some((fourth.cost + 1) as u64)]
}

/// The router advertises 10. The way for 103 is safe, since its neighbour is at 3. The one for
/// 11 is not, since its neighbour is at 10 as well.
proof fn a_detour_is_safe_and_an_equal_neighbour_is_not() {
    let table = three_links(Some(at(12)), at(10));
    let answers = three_answers(at(10));
    assert(table.safe(answers, route(2, at(8), 10)));
    assert(table.safe(answers, route(3, at(3), 103)));
    assert(table.selectable(answers, route(4, at(10), 11)));
    assert(!table.safe(answers, route(4, at(10), 11)));
}

/// What was once advertised counts, also when the offer is worse now.
proof fn the_best_that_was_advertised_counts() {
    let table = three_links(Some(at(9)), at(9));
    assert(table.offer() == Some(at(10)));
    assert(better(at(9), at(10)));
    assert(!table.safe(three_answers(at(9)), route(4, at(9), 10)));
}

/// An old sequence number is worse than any cost at the new one, and a new one better.
proof fn the_sequence_number_comes_first() {
    let old = Distance { sequence: 6, cost: 1u64 };
    assert(three_links(None, old).selectable(three_answers(old), route(4, old, 2)));
    assert(!three_links(None, old).safe(three_answers(old), route(4, old, 2)));
    let new = Distance { sequence: 8, cost: 99u64 };
    assert(three_links(Some(at(9)), new).safe(three_answers(new), route(4, new, 100)));
}

/// The cost of link 2 went up to 30. Link 4 is much better now, but its neighbour is no closer
/// than the router once was. So the router asks over it. Nothing would help link 3.
proof fn a_better_route_that_the_past_forbids() {
    let table = Table {
        selected: Some(route(2, at(8), 30)),
        blocked: seq![route(4, at(20), 21)],
        ..three_links(Some(at(10)), at(20))
    };
    let table = Table { reports: table.reports.insert(3, report(at(40))), ..table };
    assert(table.is_blocked(three_answers(at(20)), table.blocked[0]));
    assert(table.needs(4, 8));
    assert forall|answers: Answers<int, u64>, r: Route<int, u64>| r.link == 3 implies
        !#[trigger] table.is_blocked(answers, r) by {}
    // Nor would it help if the policy refused link 4.
    let refused = three_answers(at(20)).insert(4, None);
    assert(!table.is_blocked(refused, table.blocked[0]));
}

/// A policy that wants a route only for its own packets selects none. The routes are there
/// all the same, and nothing is announced.
proof fn a_route_for_own_packets_only() {
    let table = Table { selected: None, ..three_links(None, at(10)) };
    let answers = three_answers(at(10));
    assert(table.safe(answers, route(2, at(8), 10)));
    assert(table.safe(answers, route(3, at(3), 103)));
    assert(table.safe(answers, route(4, at(10), 11)));
    assert(table.offer() is None);
    assert forall|distance: Option<Distance<u64>>| !#[trigger] table.announces(distance) by {}
}

/// A link that adds nothing can't be used, even if the policy says so.
proof fn a_link_must_cost_something() {
    let table = three_links(None, at(10));
    let answers = three_answers(at(10)).insert(3, Some(3u64));
    assert forall|r: Route<int, u64>| r.link == 3 implies !#[trigger] table.selectable(answers, r) by {}
}

spec fn comes(distance: Option<Distance<u64>>) -> Event<int, int, u64> {
    let update = Update { destination: 5int, distance };
    Event::ReceiveUpdate { link: 4int, update, expires_at: 100 }
}

/// A withdrawal doesn't lower the bar. An older update that comes after it can't be used unless it
/// beats everything that the router advertised.
proof fn an_old_update_after_a_withdrawal(
    before: Table<int, u64>,
    withdrawn: Table<int, u64>,
    after: Table<int, u64>,
)
    requires
        before.best_advertised == Some(at(9)),
        table_step(5, before, comes(None), withdrawn, any_choice()),
        table_step(5, withdrawn, comes(Some(at(9))), after, any_choice()),
    ensures
        after.reports[4] == report(at(9)),
        forall|i: int| 0 <= i < after.hops.len() ==> (#[trigger] after.hops[i]).link != 4,
{
    assert(is_consistent(after));
    assert(forall|i: int|
        0 <= i < after.hops.len() ==> after.hops.contains(#[trigger] after.hops[i]));
}

/// Without a withdrawal in between, a lower number changes nothing. The time stays as well.
proof fn a_late_update_changes_no_report(before: Table<int, u64>)
    requires
        before.reports.contains_key(4),
        before.reports[4] == report(at(9)),
{
    let old = Distance { sequence: 6, cost: 1u64 };
    assert(before.next_reports(comes(Some(old))) == before.reports);
    assert(before.next_reports(comes(Some(at(20))))[4] == report(at(20)));
}

/// After the loss of its only good route a router asks for the next number, and the
/// destination goes up by one, whatever the request says.
proof fn a_request_raises_the_number_by_one(asking: State<int, int, u64>, asked: State<int, int, u64>)
    requires
        asking.tables.contains_key(5),
        asking.tables[5] == (Table {
            selected: None,
            reports: map![4int => report(at(20))],
            blocked: seq![route(4, at(20), 21)],
            ..three_links(Some(at(9)), at(20))
        }),
        asked.node == 5,
        asked.links.contains(1),
        asked.sequence == 7,
{
    let request = Request { destination: 5int, sequence: 8, forwards: asking.limits.request_forwards };
    assert(asking.tables[5].blocked[0].link == 4);
    assert(asking.asks(OutgoingRequest { link: 4, request }));
    assert(asked.next_sequence(Event::ReceiveRequest { link: 1, request }) == 8);
    let greedy = Request { sequence: u64::MAX, ..request };
    assert(asked.next_sequence(Event::ReceiveRequest { link: 1, request: greedy }) == 8);
    let last = State { sequence: u64::MAX, ..asked };
    assert(last.next_sequence(Event::ReceiveRequest { link: 1, request: greedy }) == u64::MAX);
}

// A network: A - B - D. Node 1 is A, 2 is B, 3 is D. A link is named after both ends, the own
// one first. The link from A to B costs 2, the one from B to D costs 3.

pub open spec fn wiring() -> Wiring<int, int> {
    |end: End<int, int>| End { node: end.link % 10, link: (end.link % 10) * 10 + end.link / 10 }
}

pub type Net = Network<int, int, u64>;

pub type Tables = Map<int, Table<int, u64>>;

pub open spec fn fresh_router(node: int, sequence: u64) -> State<int, int, u64> {
    started(node, 0, sequence, Limits { destinations: 10, request_forwards: 10 })
}

/// The network after an action. For a turn, `tables` are those of the router afterwards.
pub open spec fn after(before: Net, action: Action<int, int, u64>, tables: Tables) -> Net {
    match action {
        Action::Start { router } => with_start(before, router),
        Action::Turn { node, event } => {
            let old = before.routers[node];
            let links = old.next_links(event);
            let sequence = old.next_sequence(event);
            with_turn(before, node, event, State { links, sequence, tables, ..old })
        },
    }
}

/// A table with one report and its route, which is selected.
pub open spec fn one_route(link: int, from: Distance<u64>, cost: u64, best: Option<Distance<u64>>) -> Table<
    int,
    u64,
> {
    Table {
        reports: map![link => report(from)],
        best_advertised: best,
        selected: Some(route(link, from, cost)),
        hops: seq![route(link, from, cost)],
        blocked: Seq::empty(),
    }
}

pub proof fn one_route_is_consistent(link: int, from: Distance<u64>, cost: u64, best: Option<Distance<u64>>)
    requires
        from.cost < cost,
        beats(from, best),
    ensures
        one_route(link, from, cost, best).consistent(map![link => Some(cost)]),
{
    let table = one_route(link, from, cost, best);
    let answers = map![link => Some(cost)];
    assert(answers.dom() =~= table.reports.dom());
    assert forall|r: Route<int, u64>| #[trigger] table.hops.contains(r) <==> table.safe(answers, r) by {
        assert(table.hops[0] == route(link, from, cost));
    }
}

pub open spec fn start(node: int, sequence: u64) -> Action<int, int, u64> {
    Action::Start { router: fresh_router(node, sequence) }
}

pub open spec fn add_link(node: int, link: int) -> Action<int, int, u64> {
    Action::Turn { node, event: Event::AddLink { link } }
}

pub open spec fn advertise(node: int) -> Action<int, int, u64> {
    Action::Turn { node, event: Event::Advertise }
}

pub open spec fn receive(node: int, link: int, distance: Distance<u64>) -> Action<int, int, u64> {
    let update = Update { destination: 3int, distance: Some(distance) };
    Action::Turn { node, event: Event::ReceiveUpdate { link, update, expires_at: 100 } }
}

pub open spec fn first(cost: u64) -> Distance<u64> {
    Distance { sequence: 0, cost }
}

pub open spec fn no_tables() -> Tables {
    Map::empty()
}

/// D and B tell what they know, and A learns the way through B.
spec fn discovery() -> Seq<Net> {
    let n0 = empty_network();
    let n1 = after(n0, start(3, 0), no_tables());
    let n2 = after(n1, start(2, 0), no_tables());
    let n3 = after(n2, start(1, 0), no_tables());
    let n4 = after(n3, add_link(3, 32), no_tables());
    let n5 = after(n4, add_link(2, 23), no_tables());
    let n6 = after(n5, add_link(2, 21), no_tables());
    let n7 = after(n6, add_link(1, 12), no_tables());
    let n8 = after(n7, advertise(3), no_tables());
    let n9 = after(n8, receive(2, 23, first(0)), map![3int => one_route(23, first(0), 3, None)]);
    let n10 = after(n9, advertise(2), map![3int => one_route(23, first(0), 3, Some(first(3)))]);
    let n11 = after(n10, receive(1, 12, first(3)), map![3int => one_route(12, first(3), 5, None)]);
    seq![n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11]
}

/// A router without tables takes in its first report and selects the route.
pub proof fn learns(network: Net, node: int, link: int, from: Distance<u64>, cost: u64)
    requires
        network.routers[node].node == node,
        node != 3,
        network.routers[node].links.contains(link),
        network.routers[node].tables == no_tables(),
        network.routers[node].limits.destinations == 10,
        from.cost < cost,
    ensures
        ({
            let update = Update { destination: 3int, distance: Some(from) };
            let event = Event::ReceiveUpdate { link, update, expires_at: 100 };
            let tables = map![3int => one_route(link, from, cost, None)];
            step(
                network.routers[node],
                event,
                State { tables, ..network.routers[node] },
                any_choice(),
            )
        }),
{
    let router = network.routers[node];
    let update = Update { destination: 3int, distance: Some(from) };
    let event = Event::ReceiveUpdate { link, update, expires_at: 100 };
    let tables = map![3int => one_route(link, from, cost, None)];
    one_route_is_consistent(link, from, cost, None);
    assert(router.accepts(link, update));
    assert(router.touches(event, 3));
    assert(tables[3].reports =~= router.table(3).next_reports(event));
}

/// The conditions of `loop_free` are met by an ordinary network in which packets flow.
proof fn a_network_that_works()
    ensures
        is_run(wiring(), discovery()),
        transfer(discovery()[11], wiring(), 3, End { node: 1, link: 12 }),
        transfer(discovery()[11], wiring(), 3, End { node: 2, link: 23 }),
        acyclic(discovery()[11], wiring(), 3),
{
    let run = discovery();
    let w = wiring();
    one_route_is_consistent(23, first(0), 3, None);
    one_route_is_consistent(23, first(0), 3, Some(first(3)));
    one_route_is_consistent(12, first(3), 5, None);
    assert(acts(run[0], w, start(3, 0), run[1]));
    assert(acts(run[1], w, start(2, 0), run[2]));
    assert(acts(run[2], w, start(1, 0), run[3]));
    assert(acts(run[3], w, add_link(3, 32), run[4]));
    assert(acts(run[4], w, add_link(2, 23), run[5]));
    assert(acts(run[5], w, add_link(2, 21), run[6]));
    assert(acts(run[6], w, add_link(1, 12), run[7]));
    assert(acts(run[7], w, advertise(3), run[8]));
    learns(run[8], 2, 23, first(0), 3);
    assert(acts(run[8], w, receive(2, 23, first(0)), run[9]));
    assert(acts(run[9], w, advertise(2), run[10]));
    learns(run[10], 1, 12, first(3), 5);
    assert(acts(run[10], w, receive(1, 12, first(3)), run[11]));
    assert(run[11].routers[1].table(3).hops[0].link == 12);
    assert(run[11].routers[2].table(3).hops[0].link == 23);
    assert forall|i: int| 0 <= i < run.len() - 1 implies next(#[trigger] run[i], w, run[i + 1]) by {
        if i < 4 {
            assert(i == 0 || i == 1 || i == 2 || i == 3);
        } else if i < 8 {
            assert(i == 4 || i == 5 || i == 6 || i == 7);
        } else {
            assert(i == 8 || i == 9 || i == 10);
        }
    }
    loop_free(w, run, 11, 3);
}

} // verus!
