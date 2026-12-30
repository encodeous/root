//! What one round does, for one destination.
use crate::loop_free::*;
use crate::network::*;
use crate::order::*;
use crate::recovery::*;
use root::model::*;
use root::{Distance, OutgoingRequest, Request, Route, Update};
use vstd::laws_cmp::obeys_cmp;
use vstd::prelude::*;

verus! {

// Short names.

pub(crate) open spec fn has<N, L, C>(network: Network<N, L, C>, n: N) -> bool {
    network.routers.contains_key(n)
}

pub(crate) open spec fn other<N, L>(wiring: Wiring<N, L>, n: N, l: L) -> N {
    wiring(End { node: n, link: l }).node
}

pub(crate) open spec fn number<N, L, C>(network: Network<N, L, C>, d: N) -> u64 {
    network.routers[d].sequence
}

pub(crate) open spec fn table<N, L, C: Ord>(network: Network<N, L, C>, d: N, n: N) -> Table<L, C> {
    network.routers[n].table(d)
}

/// What `n` tells its neighbours.
pub(crate) open spec fn offer<N, L, C: Ord>(network: Network<N, L, C>, d: N, n: N) -> Option<Distance<C>> {
    if n == d {
        Some(network.routers[d].own_distance())
    } else {
        table(network, d, n).offer()
    }
}

pub(crate) open spec fn report<L, C>(table: Table<L, C>, l: L) -> Option<Distance<C>> {
    if table.reports.contains_key(l) {
        Some(table.reports[l].distance)
    } else {
        None
    }
}

/// The table goes by what `extend` answers now, and a route is selected if there is one.
pub(crate) open spec fn settled<L, C: Ord>(extend: spec_fn(L, C) -> Option<C>, table: Table<L, C>) -> bool {
    let answers = answers_of(extend, table.reports);
    &&& table.consistent(answers)
    &&& forall|route: Route<L, C>| #[trigger]
        table.selectable(answers, route) ==> table.selected is Some
}

/// The links and all that never changes are the same.
pub(crate) open spec fn same_frame<N, L, C>(a: State<N, L, C>, b: State<N, L, C>) -> bool {
    a.node == b.node && a.zero == b.zero && a.limits == b.limits && a.links == b.links
}

// What holds in every network, on top of `holds`.

pub(crate) open spec fn sound<N, L, C: Ord>(network: Network<N, L, C>, wiring: Wiring<N, L>) -> bool {
    &&& holds(network, wiring)
    // Nobody speaks about a destination that never was there.
    &&& forall|m: Sent<N, L, C>| #[trigger]
        network.sent.contains(m) ==> network.routers.contains_key(m.destination)
    &&& forall|n: N, d: N| #[trigger]
        network.routers.contains_key(n) && #[trigger] network.routers[n].tables.contains_key(d)
            ==> d != n && network.routers.contains_key(d)
    // Reports go with their link.
    &&& forall|n: N, d: N, l: L| #[trigger]
        network.routers.contains_key(n) && #[trigger] network.routers[n].table(
            d,
        ).reports.contains_key(l) ==> network.routers[n].links.contains(l)
}

/// Nobody has heard of a higher number than the destination has.
pub(crate) open spec fn numbered<N, L, C: Ord>(network: Network<N, L, C>, d: N) -> bool {
    &&& forall|m: Sent<N, L, C>| #[trigger]
        network.sent.contains(m) && m.destination == d ==> m.distance.sequence <= number(network, d)
    &&& forall|n: N| #[trigger]
        network.routers.contains_key(n) && n != d ==> (table(network, d, n).best_advertised matches Some(
            best,
        ) ==> best.sequence <= number(network, d))
}

proof fn action_keeps_sound<N, L, C: Ord>(
    before: Network<N, L, C>,
    wiring: Wiring<N, L>,
    action: Action<N, L, C>,
    after: Network<N, L, C>,
    d: N,
)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        acts(before, wiring, action, after),
    ensures
        sound(after, wiring),
        numbered(before, d) && (before.routers.contains_key(d) ==> number(after, d) >= number(
            before,
            d,
        )) ==> numbered(after, d),
{
    action_keeps_it(before, wiring, action, after);
    if let Action::Turn { node, event } = action {
        let (old, new) = (before.routers[node], after.routers[node]);
        assert forall|m: Sent<N, L, C>| #[trigger] after.sent.contains(m) implies {
            &&& after.routers.contains_key(m.destination)
            &&& before.sent.contains(m) || m.destination == node && m.distance.sequence
                == old.sequence || exists|m2: Sent<N, L, C>| #[trigger]
                before.sent.contains(m2) && m2.destination == m.destination && m2.distance.sequence
                    == m.distance.sequence
        } by {
            if !before.sent.contains(m) && m.destination != node {
                offer_was_heard(before, wiring, node, m.destination);
            }
        }
        assert forall|n: N, e: N| #[trigger]
            after.routers.contains_key(n) && #[trigger] after.routers[n].tables.contains_key(
                e,
            ) implies e != n && after.routers.contains_key(e) by {
            if n == node && !old.tables.contains_key(e) {
                assert(old.touches(event, e));
            }
        }
        assert forall|n: N, e: N, l: L| #[trigger]
            after.routers.contains_key(n) && #[trigger] after.routers[n].table(
                e,
            ).reports.contains_key(l) implies after.routers[n].links.contains(l) by {
            assert(before.routers.contains_key(n));
            if n == node {
                assert(new.tables.contains_key(e));
                assert(old.table(e).reports.contains_key(l) || event is ReceiveUpdate);
            }
        }
        if numbered(before, d) && number(after, d) >= number(before, d) {
            assert forall|n: N| #[trigger] after.routers.contains_key(n) && n != d implies (
            table(after, d, n).best_advertised matches Some(best) ==> best.sequence <= number(
                after,
                d,
            )) by {
                if n == node && table(before, d, n).offer() is Some {
                    offer_was_heard(before, wiring, node, d);
                }
                assert(before.routers.contains_key(n));
            }
        }
    }
}

/// An offer has the number of a report, and that was sent by a neighbour.
proof fn offer_was_heard<N, L, C: Ord>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    n: N,
    d: N,
)
    requires
        sound(network, wiring),
        network.routers.contains_key(n),
        table(network, d, n).offer() is Some,
    ensures
        exists|m: Sent<N, L, C>| #[trigger]
            network.sent.contains(m) && m.destination == d && m.distance.sequence == table(
                network,
                d,
                n,
            ).offer().unwrap().sequence,
{
    let t = network.routers[n].table(d);
    assert(is_consistent(t));
    let route = t.selected.unwrap();
    assert(t.reports.contains_key(route.link));
    let from = wiring(End { node: n, link: route.link });
    assert(network.sent.contains(Sent { from, destination: d, distance: reported(route) }));
}

/// No offer has a higher number than the destination.
pub(crate) proof fn offer_is_numbered<N, L, C: Ord>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    d: N,
    n: N,
)
    requires
        sound(network, wiring),
        numbered(network, d),
        has(network, n),
        n != d,
        offer(network, d, n) is Some,
    ensures
        offer(network, d, n).unwrap().sequence <= number(network, d),
{
    offer_was_heard(network, wiring, n, d);
}

pub(crate) proof fn history_is_sound<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    history: Seq<Network<N, L, C>>,
    d: N,
    i: int,
)
    requires
        obeys_cmp::<C>(),
        is_run(wiring, history),
        0 <= i < history.len(),
    ensures
        sound(history[i], wiring),
        number_is_kept(history, d) ==> numbered(history[i], d),
    decreases i,
{
    if i == 0 {
        assert(holds(history[0], wiring));
    } else {
        history_is_sound(wiring, history, d, i - 1);
        assert(next(history[i - 1], wiring, history[i - 1 + 1]));
        let action = choose|action: Action<N, L, C>| #[trigger]
            acts(history[i - 1], wiring, action, history[i]);
        action_keeps_sound(history[i - 1], wiring, action, history[i], d);
    }
}

// The three parts of a round.

/// None of these turns changes links or starts a router.
pub(crate) open spec fn calm<N, L, C>(turns: Seq<Turn<N, L, C>>) -> bool {
    forall|i: int|
        0 <= i < turns.len() ==> !((#[trigger] turns[i]).event is AddLink) && !(
        turns[i].event is RemoveLink)
}

/// What one turn does to one router: nothing, if it is another one's turn.
pub(crate) open spec fn turns_to<N, L, C: Ord>(
    policies: Policies<N, L, C>,
    n: N,
    before: State<N, L, C>,
    turn: Turn<N, L, C>,
    after: State<N, L, C>,
) -> bool {
    if turn.node == n {
        step(before, turn.event, after, policies(n))
    } else {
        after == before
    }
}

pub(crate) proof fn last_turn<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    before: Network<N, L, C>,
    turns: Seq<Turn<N, L, C>>,
    after: Network<N, L, C>,
) -> (middle: Network<N, L, C>)
    requires
        turns.len() > 0,
        plays(wiring, policies, before, turns, after),
    ensures
        plays(wiring, policies, before, turns.drop_last(), middle),
        takes_turn(wiring, policies, middle, turns.last(), after),
        forall|n: N| #[trigger]
            has(middle, n) ==> turns_to(
                policies,
                n,
                middle.routers[n],
                turns.last(),
                after.routers[n],
            ),
{
    let run = choose|run: Seq<Network<N, L, C>>| #[trigger]
        plays_through(wiring, policies, turns, run) && run.first() == before && run.last() == after;
    let (rest, start) = (turns.drop_last(), run.drop_last());
    assert(forall|i: int| 0 <= i < rest.len() ==> #[trigger] rest[i] == turns[i]);
    assert(plays_through(wiring, policies, rest, start));
    let i = turns.len() - 1;
    assert(takes_turn(wiring, policies, run[i], turns[i], run[i + 1]));
    start.last()
}

pub(crate) proof fn plays_calmly<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    before: Network<N, L, C>,
    turns: Seq<Turn<N, L, C>>,
    after: Network<N, L, C>,
    d: N,
)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        plays(wiring, policies, before, turns, after),
        calm(turns),
    ensures
        sound(after, wiring),
        after.routers.dom() == before.routers.dom(),
        forall|n: N| #[trigger]
            has(before, n) ==> same_frame(before.routers[n], after.routers[n]),
        has(before, d) ==> number(after, d) >= number(before, d),
        has(before, d) && numbered(before, d) ==> numbered(after, d),
    decreases turns.len(),
{
    if turns.len() > 0 {
        let Turn { node, event } = turns.last();
        let middle = last_turn(wiring, policies, before, turns, after);
        assert(turns[turns.len() - 1].event == event);
        assert(calm(turns.drop_last())) by {
            assert forall|i: int| 0 <= i < turns.len() - 1 implies !((
            #[trigger] turns.drop_last()[i]).event is AddLink) && !(
            turns.drop_last()[i].event is RemoveLink) by {
                assert(turns[i] == turns.drop_last()[i]);
            }
        }
        plays_calmly(wiring, policies, before, turns.drop_last(), middle, d);
        action_keeps_sound(middle, wiring, Action::Turn { node, event }, after, d);
        assert(middle.routers[node].node == node);
        assert(after.routers.dom() =~= middle.routers.dom());
    }
}

/// Advertising raises the promise to the offer and changes nothing else.
pub(crate) proof fn part_one<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    before: Network<N, L, C>,
    turns: Seq<Turn<N, L, C>>,
    after: Network<N, L, C>,
    d: N,
    n: N,
)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        plays(wiring, policies, before, turns, after),
        forall|i: int| 0 <= i < turns.len() ==> (#[trigger] turns[i]).event is Advertise,
        has(before, n),
    ensures
        after.routers[n].sequence == before.routers[n].sequence,
        ({
            let (old, new) = (table(before, d, n), table(after, d, n));
            let raised = best(old.best_advertised, old.offer());
            &&& new == (Table { best_advertised: new.best_advertised, ..old })
            &&& new.best_advertised == old.best_advertised || new.best_advertised == raised
            &&& (exists|i: int| 0 <= i < turns.len() && (#[trigger] turns[i]).node == n)
                ==> new.best_advertised == raised
        }),
    decreases turns.len(),
{
    if turns.len() > 0 {
        distance_order::<C>();
        let rest = turns.drop_last();
        let middle = last_turn(wiring, policies, before, turns, after);
        assert(forall|i: int| 0 <= i < rest.len() ==> #[trigger] rest[i] == turns[i]);
        plays_calmly(wiring, policies, before, rest, middle, d);
        part_one(wiring, policies, before, rest, middle, d, n);
        assert(has(middle, n));
        assert(turns[turns.len() - 1] == turns.last());
        if exists|i: int| 0 <= i < turns.len() && (#[trigger] turns[i]).node == n {
            let i = choose|i: int| 0 <= i < turns.len() && (#[trigger] turns[i]).node == n;
            assert(i < rest.len() ==> rest[i].node == n);
        }
    }
}

/// One of the turns brings `n` this news about `d` over this link.
pub(crate) open spec fn updated<N, L, C>(
    turns: Seq<Turn<N, L, C>>,
    d: N,
    n: N,
    news: spec_fn(L) -> Option<Distance<C>>,
    l: L,
) -> bool {
    exists|i: int|
        0 <= i < turns.len() && #[trigger] turns[i].node == n && (
        turns[i].event matches Event::ReceiveUpdate { link, update, .. } && link == l
            && update.destination == d && update.distance == news(l))
}

/// No news has a lower number than the report that it replaces.
pub(crate) open spec fn in_order<L, C: Ord>(
    table: Table<L, C>,
    news: spec_fn(L) -> Option<Distance<C>>,
) -> bool {
    forall|l: L| #[trigger]
        news(l) is Some && report(table, l) is Some ==> report(table, l).unwrap().sequence <= news(
            l,
        ).unwrap().sequence
}

/// This is the news over a link, or older than the report at the start.
pub(crate) open spec fn is_news_or_late<L, C: Ord>(
    start: Table<L, C>,
    news: spec_fn(L) -> Option<Distance<C>>,
    l: L,
    distance: Option<Distance<C>>,
) -> bool {
    distance == news(l) || {
        &&& news(l) is Some
        &&& distance matches Some(old) && start.is_late(l, old)
    }
}

/// Every update about `d` that comes to `n` says this, or is too late for it.
pub(crate) open spec fn brings<N, L, C: Ord>(
    turns: Seq<Turn<N, L, C>>,
    d: N,
    n: N,
    start: Table<L, C>,
    news: spec_fn(L) -> Option<Distance<C>>,
) -> bool {
    forall|i: int|
        0 <= i < turns.len() ==> ((#[trigger] turns[i]).event matches Event::ReceiveUpdate {
            link,
            update,
            ..
        } && (turns[i].node == n && update.destination == d ==> is_news_or_late(
            start,
            news,
            link,
            update.distance,
        )))
}

/// Updates replace the reports, and nothing else.
proof fn part_two<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    before: Network<N, L, C>,
    turns: Seq<Turn<N, L, C>>,
    after: Network<N, L, C>,
    d: N,
    n: N,
    news: spec_fn(L) -> Option<Distance<C>>,
)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        plays(wiring, policies, before, turns, after),
        has(before, n),
        has(before, d),
        n != d,
        brings(turns, d, n, table(before, d, n), news),
        in_order(table(before, d, n), news),
    ensures
        after.routers[n].sequence == before.routers[n].sequence,
        ({
            let (old, new) = (table(before, d, n), table(after, d, n));
            &&& new.best_advertised == old.best_advertised
            &&& forall|l: L|
                {
                    &&& #[trigger] report(new, l) == report(old, l) || report(new, l) == news(l)
                    &&& updated(turns, d, n, news, l) && before.routers[n].links.contains(l) ==> {
                        &&& report(new, l) is None || report(new, l) == news(l)
                        &&& before.routers[n].limits.destinations + 1 >= before.routers.len()
                            ==> report(new, l) == news(l)
                    }
                }
            &&& (exists|last: Table<L, C>| #[trigger] policies(n)(d, last, new)) || (new == old
                && forall|l: L|
                #![trigger report(new, l)]
                updated(turns, d, n, news, l) && before.routers[n].links.contains(l) ==> report(
                    new,
                    l,
                ) is None)
        }),
    decreases turns.len(),
{
    if turns.len() > 0 {
        let rest = turns.drop_last();
        let middle = last_turn(wiring, policies, before, turns, after);
        assert(forall|i: int| 0 <= i < rest.len() ==> #[trigger] rest[i] == turns[i]);
        plays_calmly(wiring, policies, before, rest, middle, d);
        part_two(wiring, policies, before, rest, middle, d, n, news);
        assert(has(middle, n));
        let last = turns[turns.len() - 1];
        assert(last == turns.last());
        assert(middle.routers[n].node == n);
        let (mid, new) = (table(middle, d, n), table(after, d, n));
        room_for(middle, wiring, d, n);
        assert forall|l: L|
            {
                &&& #[trigger] report(new, l) == report(table(before, d, n), l) || report(new, l)
                    == news(l)
                &&& updated(turns, d, n, news, l) && before.routers[n].links.contains(l) ==> {
                    &&& report(new, l) is None || report(new, l) == news(l)
                    &&& before.routers[n].limits.destinations + 1 >= before.routers.len() ==> report(
                        new,
                        l,
                    ) == news(l)
                }
            } by {
            assert(report(mid, l) == report(mid, l));
            if updated(turns, d, n, news, l) && !updated(rest, d, n, news, l) {
                let i = choose|i: int|
                    0 <= i < turns.len() && #[trigger] turns[i].node == n && (
                    turns[i].event matches Event::ReceiveUpdate { link, update, .. } && link == l
                        && update.destination == d && update.distance == news(l));
                assert(i < rest.len() ==> rest[i].node == n);
                assert(i == turns.len() - 1);
            }
        }
        if !(exists|last: Table<L, C>| #[trigger] policies(n)(d, last, new)) {
            if last.node == n && middle.routers[n].touches(last.event, d) {
                assert(policies(n)(d, mid, new));
            }
            assert(new == mid);
            assert forall|l: L|
                #![trigger report(new, l)]
                updated(turns, d, n, news, l) && before.routers[n].links.contains(l) implies report(
                new,
                l,
            ) is None by {
                if !updated(rest, d, n, news, l) {
                    let i = choose|i: int|
                        0 <= i < turns.len() && #[trigger] turns[i].node == n && (
                        turns[i].event matches Event::ReceiveUpdate { link, update, .. } && link == l
                            && update.destination == d && update.distance == news(l));
                    assert(i < rest.len() ==> rest[i].node == n);
                    assert(!middle.routers[n].tables.contains_key(d));
                }
            }
        }
    }
}

/// A router that knows of fewer destinations than there are others has room for one more.
proof fn room_for<N, L, C: Ord>(network: Network<N, L, C>, wiring: Wiring<N, L>, d: N, n: N)
    requires
        sound(network, wiring),
        has(network, n),
        has(network, d),
        n != d,
    ensures
        network.routers[n].tables.contains_key(d) || network.routers[n].tables.len() + 2
            <= network.routers.len(),
{
    let known = network.routers[n].tables.dom();
    if !known.contains(d) {
        let others = network.routers.dom().remove(n).remove(d);
        assert(known.subset_of(others)) by {
            assert forall|e: N| #[trigger] known.contains(e) implies others.contains(e) by {
                assert(network.routers[n].tables.contains_key(e));
            }
        }
        vstd::set_lib::lemma_len_subset(known, others);
    }
}

// A route gets no worse, unless a report does.

/// The number is no older, and the cost no higher.
pub(crate) open spec fn no_worse<C: Ord>(a: Distance<C>, b: Distance<C>) -> bool {
    a.sequence >= b.sequence && !less(b.cost, a.cost)
}

pub(crate) open spec fn still<C: Ord>(now: Option<Distance<C>>, once: Distance<C>) -> bool {
    now matches Some(now) && no_worse(now, once)
}

/// Over this link came a report that could stand for `once`, and now it is worse or gone.
pub(crate) open spec fn let_down<L, C: Ord>(
    extend: spec_fn(L, C) -> Option<C>,
    table: Table<L, C>,
    news: spec_fn(L) -> Option<Distance<C>>,
    once: Distance<C>,
    l: L,
) -> bool {
    report(table, l) matches Some(old) && {
        &&& !still(news(l), old)
        &&& beats(old, table.best_advertised)
        &&& extend(l, old.cost) matches Some(sum) && less(old.cost, sum) && no_worse(
            Distance { sequence: old.sequence, cost: sum },
            once,
        )
    }
}

/// One update.
proof fn one_update_keeps<N, L, C: Ord>(
    extend: spec_fn(L, C) -> Option<C>,
    start: Table<L, C>,
    before: Table<L, C>,
    after: Table<L, C>,
    news: spec_fn(L) -> Option<Distance<C>>,
    once: Distance<C>,
)
    requires
        obeys_cmp::<C>(),
        keeps_order(extend),
        settled(extend, before),
        still(before.offer(), once),
        covers(before.best_advertised, once),
        before.best_advertised == start.best_advertised,
        after.best_advertised == before.best_advertised,
        forall|k: L| #[trigger] report(before, k) == report(start, k) || report(before, k) == news(k),
        forall|k: L| #[trigger] report(after, k) == report(before, k) || report(after, k) == news(k),
        chooses_steadily(extend, before, after),
    ensures
        settled(extend, after),
        still(after.offer(), once) || exists|k: L| #[trigger]
            let_down(extend, start, news, once, k),
{
    distance_order::<C>();
    total_order::<C>();
    let route = before.selected.unwrap();
    let k = route.link;
    let answers = answers_of(extend, before.reports);
    assert(before.selectable(answers, route));
    let old = reported(route);
    assert(report(before, k) == Some(old));
    let now = report(after, k);
    if still(now, old) {
        let now = now.unwrap();
        let sum = extend(k, now.cost).unwrap();
        let same = Route { link: k, sequence: now.sequence, reported: now.cost, cost: sum };
        assert(!less(old.cost, now.cost));
        assert(extend(k, old.cost) == Some(route.cost));
        let answers = answers_of(extend, after.reports);
        let best = after.best_advertised.unwrap();
        assert(better(old, best));
        assert(better(now, best));
        assert(answers[k] == Some(sum));
        assert(after.selectable(answers, same));
        let chosen = after.selected.unwrap();
        assert(after.selectable(answers, chosen));
        assert(!less(same.cost, chosen.cost));
        assert(!less(once.cost, chosen.cost));
        assert(better(reported(chosen), after.best_advertised.unwrap()));
    } else {
        assert(no_worse(old, old));
        assert(report(start, k) == Some(old));
        assert(let_down(extend, start, news, once, k));
    }
}

proof fn part_two_keeps<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    extend: spec_fn(L, C) -> Option<C>,
    before: Network<N, L, C>,
    turns: Seq<Turn<N, L, C>>,
    after: Network<N, L, C>,
    d: N,
    n: N,
    news: spec_fn(L) -> Option<Distance<C>>,
    once: Distance<C>,
)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        plays(wiring, policies, before, turns, after),
        has(before, n),
        has(before, d),
        n != d,
        brings(turns, d, n, table(before, d, n), news),
        in_order(table(before, d, n), news),
        steady(policies(n), extend),
        settled(extend, table(before, d, n)),
        still(table(before, d, n).offer(), once),
        covers(table(before, d, n).best_advertised, once),
    ensures
        still(table(after, d, n).offer(), once) || exists|l: L| #[trigger]
            let_down(extend, table(before, d, n), news, once, l),
        still(table(after, d, n).offer(), once) ==> settled(extend, table(after, d, n)),
    decreases turns.len(),
{
    if turns.len() > 0 {
        let rest = turns.drop_last();
        let middle = last_turn(wiring, policies, before, turns, after);
        assert(forall|i: int| 0 <= i < rest.len() ==> #[trigger] rest[i] == turns[i]);
        plays_calmly(wiring, policies, before, rest, middle, d);
        part_two(wiring, policies, before, rest, middle, d, n, news);
        part_two_keeps(wiring, policies, extend, before, rest, middle, d, n, news, once);
        assert(has(middle, n));
        let last = turns[turns.len() - 1];
        assert(last == turns.last());
        let (start, mid, new) = (table(before, d, n), table(middle, d, n), table(after, d, n));
        if last.node == n && middle.routers[n].touches(last.event, d) && still(mid.offer(), once) {
            assert(middle.routers[n].tables.contains_key(d));
            assert(policies(n)(d, mid, new));
            one_update_keeps::<N, L, C>(extend, start, mid, new, news, once);
        }
    }
}

/// Requests change no table.
proof fn requests_change_no_table<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    before: Network<N, L, C>,
    turns: Seq<Turn<N, L, C>>,
    after: Network<N, L, C>,
    d: N,
    n: N,
)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        plays(wiring, policies, before, turns, after),
        has(before, n),
        forall|i: int| 0 <= i < turns.len() ==> (#[trigger] turns[i]).event is ReceiveRequest,
    ensures
        table(after, d, n) == table(before, d, n),
    decreases turns.len(),
{
    if turns.len() > 0 {
        let rest = turns.drop_last();
        let middle = last_turn(wiring, policies, before, turns, after);
        assert(forall|i: int| 0 <= i < rest.len() ==> #[trigger] rest[i] == turns[i]);
        plays_calmly(wiring, policies, before, rest, middle, d);
        requests_change_no_table(wiring, policies, before, rest, middle, d, n);
        assert(has(middle, n));
        assert(turns[turns.len() - 1] == turns.last());
    }
}

/// They raise the number that they are for, by no more than they ask.
proof fn part_three<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    before: Network<N, L, C>,
    turns: Seq<Turn<N, L, C>>,
    after: Network<N, L, C>,
    d: N,
    n: N,
    bound: int,
)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        plays(wiring, policies, before, turns, after),
        has(before, n),
        before.routers[n].sequence <= bound,
        forall|i: int|
            0 <= i < turns.len() ==> ((#[trigger] turns[i]).event matches Event::ReceiveRequest {
                request,
                ..
            } && (request.destination == n ==> request.sequence <= bound)),
    ensures
        before.routers[n].sequence <= after.routers[n].sequence <= bound,
        forall|i: int|
            0 <= i < turns.len() && (#[trigger] turns[i]).node == n ==> (
            turns[i].event matches Event::ReceiveRequest { link, request } ==> (request.destination
                == n && before.routers[n].links.contains(link) ==> after.routers[n].sequence
                >= request.sequence || after.routers[n].sequence > before.routers[n].sequence)),
    decreases turns.len(),
{
    if turns.len() > 0 {
        let rest = turns.drop_last();
        let middle = last_turn(wiring, policies, before, turns, after);
        assert(forall|i: int| 0 <= i < rest.len() ==> #[trigger] rest[i] == turns[i]);
        plays_calmly(wiring, policies, before, rest, middle, d);
        part_three(wiring, policies, before, rest, middle, d, n, bound);
        assert(has(middle, n));
        assert(turns[turns.len() - 1] == turns.last());
        assert(before.routers[n].node == n);
        assert forall|i: int| 0 <= i < turns.len() && (#[trigger] turns[i]).node == n implies (
        turns[i].event matches Event::ReceiveRequest { link, request } ==> (request.destination == n
            && before.routers[n].links.contains(link) ==> after.routers[n].sequence
            >= request.sequence || after.routers[n].sequence > before.routers[n].sequence)) by {
            assert(i < rest.len() ==> rest[i] == turns[i]);
        }
    }
}

// The whole round.

/// What a router hears from the other end of each link.
pub(crate) open spec fn news<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    network: Network<N, L, C>,
    d: N,
    n: N,
) -> spec_fn(L) -> Option<Distance<C>> {
    |l: L| offer(network, d, other(wiring, n, l))
}

/// What a round does to one table. The offers of the neighbours take the place of the reports.
pub(crate) open spec fn table_passed<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    d: N,
    before: Network<N, L, C>,
    after: Network<N, L, C>,
    n: N,
) -> bool {
    let (old, new) = (table(before, d, n), table(after, d, n));
    let links = before.routers[n].links;
    let news = news(wiring, before, d, n);
    &&& new.best_advertised == best(old.best_advertised, old.offer())
    &&& forall|l: L|
        (#[trigger] report(new, l)) is Some ==> links.contains(l) && report(new, l) == news(l)
    &&& limits_suffice(before) ==> forall|l: L|
        links.contains(l) ==> #[trigger] report(new, l) == news(l)
}

/// What a round does, whatever the policies are.
pub(crate) open spec fn passed<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    d: N,
    before: Network<N, L, C>,
    after: Network<N, L, C>,
) -> bool {
    &&& sound(after, wiring)
    &&& joined(after, wiring)
    &&& after.routers.dom() == before.routers.dom()
    &&& number(after, d) >= number(before, d)
    &&& numbered(before, d) ==> numbered(after, d) && number(after, d) <= number(before, d) + 1
    &&& forall|n: N| #[trigger]
        has(before, n) ==> {
            &&& same_frame(before.routers[n], after.routers[n])
            &&& n != d ==> table_passed(wiring, d, before, after, n)
        }
}

/// Raising the promise takes no hop away and adds none.
proof fn raising_keeps_settled<L, C: Ord>(
    extend: spec_fn(L, C) -> Option<C>,
    before: Table<L, C>,
    after: Table<L, C>,
)
    requires
        obeys_cmp::<C>(),
        settled(extend, before),
        after == (Table {
            best_advertised: best(before.best_advertised, before.offer()),
            ..before
        }),
    ensures
        settled(extend, after),
{
    distance_order::<C>();
    let answers = answers_of(extend, before.reports);
    advertising_keeps_hops(before, answers);
    assert forall|route: Route<L, C>| #[trigger] after.selectable(answers, route) implies
        after.selected is Some by {
        assert(before.selectable(answers, route));
    }
}

/// If there is a report over a link, the other end always says something new.
proof fn silence_means_none<N, L, C: Ord>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    d: N,
    n: N,
    l: L,
)
    requires
        sound(network, wiring),
        joined(network, wiring),
        has(network, n),
        n != d,
        network.routers[n].links.contains(l),
        report(table(network, d, n), l) is Some || news(wiring, network, d, n)(l) is Some,
    ensures
        is_told(
            network,
            wiring,
            End { node: n, link: l },
            Update { destination: d, distance: news(wiring, network, d, n)(l) },
        ),
{
    let end = End { node: n, link: l };
    let from = wiring(end);
    let m = from.node;
    assert(network.routers[m].node == m);
    if m != d {
        if let Some(distance) = report(table(network, d, n), l) {
            assert(network.sent.contains(Sent { from, destination: d, distance }));
            assert(!network.retired.contains(End { node: m, link: from.link }));
        }
        assert(network.routers[m].tables.contains_key(d));
    }
}

/// The parts of a round, with a name for each.
#[verifier::reject_recursive_types(N)]
#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(C)]
pub(crate) struct Parts<N, L, C> {
    pub told: Seq<Turn<N, L, C>>,
    pub said: Network<N, L, C>,
    pub updates: Seq<Turn<N, L, C>>,
    pub heard: Network<N, L, C>,
    pub requests: Seq<Turn<N, L, C>>,
}

pub(crate) open spec fn parted<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    before: Network<N, L, C>,
    p: Parts<N, L, C>,
    after: Network<N, L, C>,
) -> bool {
    &&& plays(wiring, policies, before, p.told, p.said)
    &&& plays(wiring, policies, p.said, p.updates, p.heard)
    &&& plays(wiring, policies, p.heard, p.requests, after)
    &&& all_advertise(before, p.told)
    &&& only_news(wiring, d, before, p.updates)
    &&& all_news(wiring, d, before, p.updates)
    &&& requests_travel(wiring, d, before, p.heard, p.requests)
}

pub(crate) proof fn parts<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    before: Network<N, L, C>,
    after: Network<N, L, C>,
) -> (p: Parts<N, L, C>)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        round(wiring, policies, d, before, after),
    ensures
        parted(wiring, policies, d, before, p, after),
        sound(p.said, wiring),
        sound(p.heard, wiring),
        sound(after, wiring),
        p.said.routers.dom() == before.routers.dom(),
        p.heard.routers.dom() == before.routers.dom(),
        after.routers.dom() == before.routers.dom(),
        has(before, d) ==> number(after, d) >= number(before, d),
        has(before, d) && numbered(before, d) ==> numbered(p.heard, d) && numbered(after, d),
        forall|n: N| #[trigger]
            has(before, n) ==> {
                &&& same_frame(before.routers[n], p.said.routers[n])
                &&& same_frame(before.routers[n], p.heard.routers[n])
                &&& same_frame(before.routers[n], after.routers[n])
            },
{
    let (told, said, updates, heard, requests) = choose|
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
            &&& only_news(wiring, d, before, updates)
            &&& all_news(wiring, d, before, updates)
            &&& requests_travel(wiring, d, before, heard, requests)
        };
    plays_calmly(wiring, policies, before, told, said, d);
    plays_calmly(wiring, policies, said, updates, heard, d);
    plays_calmly(wiring, policies, heard, requests, after, d);
    assert forall|n: N| #[trigger] has(before, n) implies {
        &&& same_frame(before.routers[n], said.routers[n])
        &&& same_frame(before.routers[n], heard.routers[n])
        &&& same_frame(before.routers[n], after.routers[n])
    } by {
        assert(has(said, n) && has(heard, n));
    }
    Parts { told, said, updates, heard, requests }
}

/// A router stands by what it advertised, so it never offers a lower number over the same link.
proof fn news_is_in_order<N, L, C: Ord>(network: Network<N, L, C>, wiring: Wiring<N, L>, d: N, n: N)
    requires
        sound(network, wiring),
        joined(network, wiring),
        has(network, n),
        has(network, d),
    ensures
        in_order(table(network, d, n), news(wiring, network, d, n)),
{
    let (table, news) = (table(network, d, n), news(wiring, network, d, n));
    assert forall|l: L| #[trigger] news(l) is Some && report(table, l) is Some implies report(
        table,
        l,
    ).unwrap().sequence <= news(l).unwrap().sequence by {
        let from = wiring(End { node: n, link: l });
        let (m, distance) = (from.node, report(table, l).unwrap());
        assert(network.routers[n].links.contains(l));
        assert(network.sent.contains(Sent { from, destination: d, distance }));
        assert(!network.retired.contains(End { node: m, link: from.link }));
        assert(is_consistent(network.routers[m].table(d)));
    }
}

/// The updates of a round bring the offers of the neighbours.
proof fn news_are_brought<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    d: N,
    before: Network<N, L, C>,
    updates: Seq<Turn<N, L, C>>,
    n: N,
)
    requires
        sound(before, wiring),
        joined(before, wiring),
        has(before, n),
        has(before, d),
        only_news(wiring, d, before, updates),
        n != d,
    ensures
        brings(updates, d, n, table(before, d, n), news(wiring, before, d, n)),
        in_order(table(before, d, n), news(wiring, before, d, n)),
{
    news_is_in_order(before, wiring, d, n);
    let (start, news) = (table(before, d, n), news(wiring, before, d, n));
    assert forall|i: int| 0 <= i < updates.len() implies ((
    #[trigger] updates[i]).event matches Event::ReceiveUpdate { link, update, .. } && (
    updates[i].node == n && update.destination == d ==> is_news_or_late(
        start,
        news,
        link,
        update.distance,
    ))) by {
        let m = other(wiring, n, updates[i].event->ReceiveUpdate_link);
        assert(has(before, m) ==> before.routers[m].node == m);
    }
}

pub(crate) proof fn a_round<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    before: Network<N, L, C>,
    after: Network<N, L, C>,
)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        joined(before, wiring),
        has(before, d),
        round(wiring, policies, d, before, after),
    ensures
        passed(wiring, d, before, after),
{
    let p = parts(wiring, policies, d, before, after);
    assert(joined(after, wiring)) by {
        assert forall|n: N, l: L| #[trigger]
            after.routers.contains_key(n) && #[trigger] after.routers[n].links.contains(l) implies {
            let end = End { node: n, link: l };
            admitted(after, wiring(end)) && wiring(wiring(end)) == end
        } by {
            assert(has(before, n));
            assert(before.routers[n].links.contains(l));
            assert(has(before, other(wiring, n, l)));
        }
    }
    assert forall|n: N| #[trigger] has(before, n) && n != d implies table_passed(
        wiring,
        d,
        before,
        after,
        n,
    ) by {
        table_after(wiring, policies, d, before, p, after, n);
    }
    part_one(wiring, policies, before, p.told, p.said, d, d);
    assert(has(p.said, d) && has(p.heard, d));
    plays_calmly(wiring, policies, p.said, p.updates, p.heard, d);
    own_number_stays(wiring, policies, p.said, p.updates, p.heard, d);
    if numbered(before, d) {
        assert forall|i: int| 0 <= i < p.requests.len() implies ((
        #[trigger] p.requests[i]).event matches Event::ReceiveRequest { request, .. } && (
        request.destination == d ==> request.sequence <= number(before, d) + 1)) by {}
        part_three(wiring, policies, p.heard, p.requests, after, d, d, number(before, d) + 1);
    }
}

/// Only requests raise a number.
proof fn own_number_stays<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    before: Network<N, L, C>,
    turns: Seq<Turn<N, L, C>>,
    after: Network<N, L, C>,
    n: N,
)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        plays(wiring, policies, before, turns, after),
        has(before, n),
        forall|i: int| 0 <= i < turns.len() ==> (#[trigger] turns[i]).event is ReceiveUpdate,
    ensures
        after.routers[n].sequence == before.routers[n].sequence,
    decreases turns.len(),
{
    if turns.len() > 0 {
        let rest = turns.drop_last();
        let middle = last_turn(wiring, policies, before, turns, after);
        assert(forall|i: int| 0 <= i < rest.len() ==> #[trigger] rest[i] == turns[i]);
        plays_calmly(wiring, policies, before, rest, middle, n);
        own_number_stays(wiring, policies, before, rest, middle, n);
        assert(has(middle, n));
        assert(turns[turns.len() - 1] == turns.last());
    }
}

proof fn table_after<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    before: Network<N, L, C>,
    p: Parts<N, L, C>,
    after: Network<N, L, C>,
    n: N,
)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        joined(before, wiring),
        has(before, d),
        round(wiring, policies, d, before, after),
        parted(wiring, policies, d, before, p, after),
        has(before, n),
        n != d,
    ensures
        table_passed(wiring, d, before, after, n),
        table(after, d, n) == table(p.heard, d, n),
        ({
            let (old, new) = (table(before, d, n), table(after, d, n));
            &&& table(p.said, d, n) == (Table {
                best_advertised: best(old.best_advertised, old.offer()),
                ..old
            })
            &&& (exists|last: Table<L, C>| #[trigger] policies(n)(d, last, new)) || (new == table(
                p.said,
                d,
                n,
            ) && new.reports == Map::<L, Report<C>>::empty())
        }),
{
    plays_calmly(wiring, policies, before, p.told, p.said, d);
    plays_calmly(wiring, policies, p.said, p.updates, p.heard, d);
    assert(has(p.said, n) && has(p.heard, n) && has(p.said, d));
    plays_calmly(wiring, policies, p.heard, p.requests, after, d);
    part_one(wiring, policies, before, p.told, p.said, d, n);
    news_are_brought(wiring, d, before, p.updates, n);
    let news = news(wiring, before, d, n);
    part_two(wiring, policies, p.said, p.updates, p.heard, d, n, news);
    requests_change_no_table(wiring, policies, p.heard, p.requests, after, d, n);
    let (old, new) = (table(p.said, d, n), table(after, d, n));
    assert forall|l: L| before.routers[n].links.contains(l) && (report(old, l) is Some || news(
        l,
    ) is Some) implies #[trigger] updated(p.updates, d, n, news, l) by {
        assert(report(table(before, d, n), l) == report(old, l));
        silence_means_none(before, wiring, d, n, l);
        let (at, update) = (End { node: n, link: l }, Update { destination: d, distance: news(l) });
        assert(arrives_at(p.updates, at, update));
    }
    assert forall|l: L| (#[trigger] report(new, l)) is Some implies before.routers[n].links.contains(l) && report(
        new,
        l,
    ) == news(l) by {
        assert(after.routers[n].table(d).reports.contains_key(l));
        assert(has(after, n));
        assert(updated(p.updates, d, n, news, l) || !updated(p.updates, d, n, news, l));
    }
    if !(exists|last: Table<L, C>| #[trigger] policies(n)(d, last, new)) {
        assert forall|l: L| !new.reports.contains_key(l) by {
            if new.reports.contains_key(l) {
                assert(report(new, l) is Some);
                assert(updated(p.updates, d, n, news, l));
            }
        }
        assert(new.reports =~= Map::empty());
    }
}

/// What a round does to a table whose policy is steady.
pub(crate) proof fn a_steady_round<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    extend: spec_fn(L, C) -> Option<C>,
    d: N,
    before: Network<N, L, C>,
    after: Network<N, L, C>,
    n: N,
)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        joined(before, wiring),
        has(before, d),
        round(wiring, policies, d, before, after),
        has(before, n),
        n != d,
        steady(policies(n), extend),
    ensures
        settled(extend, table(after, d, n)),
        settled(extend, table(before, d, n)) ==> (table(before, d, n).offer() matches Some(once)
            ==> still(table(after, d, n).offer(), once) || exists|l: L| #[trigger]
            let_down(extend, table(before, d, n), news(wiring, before, d, n), once, l)),
{
    let p = parts(wiring, policies, d, before, after);
    table_after(wiring, policies, d, before, p, after, n);
    let (old, said, new) = (table(before, d, n), table(p.said, d, n), table(after, d, n));
    assert(has(p.said, n) && has(after, n));
    if new.reports == Map::<L, Report<C>>::empty() {
        assert(is_consistent(new));
        let answers = choose|answers: Answers<L, C>| #[trigger] new.consistent(answers);
        assert(answers =~= answers_of(extend, new.reports));
    }
    if settled(extend, old) && old.offer() is Some {
        let once = old.offer().unwrap();
        let news = news(wiring, before, d, n);
        distance_order::<C>();
        total_order::<C>();
        raising_keeps_settled(extend, old, said);
        news_are_brought(wiring, d, before, p.updates, n);
        part_two_keeps(
            wiring,
            policies,
            extend,
            p.said,
            p.updates,
            p.heard,
            d,
            n,
            news,
            once,
        );
        if !still(new.offer(), once) {
            let l = choose|l: L| #[trigger] let_down(extend, said, news, once, l);
            assert(let_down(extend, old, news, once, l));
        }
    }
}

// Requests.

pub(crate) open spec fn promised<N, L, C: Ord>(network: Network<N, L, C>, d: N, n: N) -> Option<
    Distance<C>,
> {
    table(network, d, n).best_advertised
}

/// A request goes on over a hop, never back, and over the selected one unless it came from there.
pub(crate) proof fn a_request_goes_on<N, L, C: Ord>(
    router: State<N, L, C>,
    from: L,
    request: Request<N>,
)
    requires
        is_consistent(router.table(request.destination)),
    ensures
        router.passes_on(from, request) matches Some(next) ==> next.link != from && router.table(
            request.destination,
        ).reports.contains_key(next.link),
        router.passes_on(from, request) is None ==> (router.table(
            request.destination,
        ).selected matches Some(route) ==> route.link == from || !router.links.contains(from)
            || request.destination == router.node || route.sequence >= request.sequence
            || request.forwards == 0),
{
    let t = router.table(request.destination);
    let keep = |hop: Route<L, C>| hop.link != from;
    let others = t.hops.filter(keep);
    if others.len() > 0 {
        assert(others.contains(others[0]));
        t.hops.lemma_filter_contains_rev(keep, others[0]);
    }
    if let Some(route) = t.selected {
        assert(t.hops.contains(route));
        if route.link != from {
            t.hops.lemma_filter_contains(keep, t.hops.index_of(route));
        }
    }
}

/// Every selected route leads to a router that has one as well, or to the destination.
pub(crate) open spec fn flows<N, L, C: Ord>(network: Network<N, L, C>, wiring: Wiring<N, L>, d: N) -> bool {
    forall|n: N| #[trigger]
        has(network, n) && n != d ==> (table(network, d, n).selected matches Some(route) ==> {
            let m = other(wiring, n, route.link);
            m == d || table(network, d, m).selected is Some
        })
}

/// A request goes along selected routes. Promises get better on this way, so it visits no router
/// twice, and it comes to the destination or to a router that has a number this high.
proof fn a_request_travels<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    d: N,
    before: Network<N, L, C>,
    p: Parts<N, L, C>,
    after: Network<N, L, C>,
    asking: N,
    visited: Set<N>,
    at: End<N, L>,
    request: Request<N>,
)
    requires
        obeys_cmp::<C>(),
        sound(p.heard, wiring),
        joined(p.heard, wiring),
        flows(p.heard, wiring, d),
        requests_travel(wiring, d, before, p.heard, p.requests),
        has(p.heard, d),
        has(p.heard, asking),
        numbered(p.heard, d),
        number(after, d) >= number(p.heard, d),
        // It has been to these, and comes from the last of them.
        visited.subset_of(p.heard.routers.dom().remove(d).remove(asking)),
        visited.len() + request.forwards + 2 >= p.heard.routers.len(),
        forall|v: N| #[trigger]
            visited.contains(v) && at.node != d ==> (promised(p.heard, d, at.node) matches Some(new)
                && beats(new, promised(p.heard, d, v))),
        asking != d,
        table(p.heard, d, asking).selected is None,
        // It arrives.
        admitted(p.heard, at),
        wiring(at).node == asking || visited.contains(wiring(at).node),
        at.node == d || table(p.heard, d, at.node).selected is Some,
        request.destination == d,
        p.requests.contains(
            Turn { node: at.node, event: Event::ReceiveRequest { link: at.link, request } },
        ),
        // What part three does to the number.
        forall|i: int|
            0 <= i < p.requests.len() && (#[trigger] p.requests[i]).node == d ==> (
            p.requests[i].event matches Event::ReceiveRequest { link, request } ==> (
            request.destination == d && p.heard.routers[d].links.contains(link) ==> number(after, d)
                >= request.sequence)),
    ensures
        number(after, d) >= request.sequence,
    decreases request.forwards,
{
    let turn = Turn { node: at.node, event: Event::ReceiveRequest { link: at.link, request } };
    let i = p.requests.index_of(turn);
    assert(p.requests[i] == turn);
    let z = at.node;
    let heard = p.heard;
    if z != d {
        distance_order::<C>();
        let router = heard.routers[z];
        let t = table(heard, d, z);
        let route = t.selected.unwrap();
        assert(router.node == z);
        assert(is_consistent(t));
        assert(t.reports.contains_key(route.link));
        assert(router.links.contains(route.link));
        let end = End { node: z, link: route.link };
        let next = wiring(end);
        let from = Sent { from: next, destination: d, distance: reported(route) };
        assert(heard.sent.contains(from));
        if route.sequence < request.sequence {
            let m = next.node;
            assert(heard.routers[m].node == m);
            assert(heard.routers[m].links.contains(next.link));
            assert(!heard.retired.contains(End { node: m, link: next.link }));
            assert(m != d ==> (promised(heard, d, m) matches Some(new) && beats(
                new,
                promised(heard, d, z),
            )));
            assert(has(heard, z));
            assert(m == other(wiring, z, route.link));
            assert(m == d || table(heard, d, m).selected is Some);
            // Not the way that it came.
            assert(route.link != at.link) by {
                assert(m == d || m != asking);
            }
            let there = heard.routers.dom().remove(d).remove(asking);
            let seen = visited.insert(z);
            assert(!visited.contains(z));
            assert(seen.subset_of(there));
            vstd::set_lib::lemma_len_subset(seen, there);
            assert(request.forwards > 0);
            let passed = Request { forwards: (request.forwards - 1) as u32, ..request };
            let sent = OutgoingRequest { link: route.link, request: passed };
            a_request_goes_on(router, at.link, request);
            assert(router.passes_on(at.link, request) == Some(sent));
            assert(request_arrives(wiring, p.requests, z, sent));
            assert(wiring(next) == end);
            assert(admitted(heard, next));
            a_request_travels(wiring, d, before, p, after, asking, seen, next, passed);
        }
    }
}

/// Requests raise the number of the destination to what they ask for.
proof fn requests_raise<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    before: Network<N, L, C>,
    p: Parts<N, L, C>,
    after: Network<N, L, C>,
)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        sound(p.said, wiring),
        sound(p.heard, wiring),
        has(before, d),
        has(p.said, d),
        has(p.heard, d),
        parted(wiring, policies, d, before, p, after),
        numbered(before, d),
    ensures
        number(after, d) >= number(p.heard, d),
        forall|i: int|
            0 <= i < p.requests.len() && (#[trigger] p.requests[i]).node == d ==> (
            p.requests[i].event matches Event::ReceiveRequest { link, request } ==> (
            request.destination == d && p.heard.routers[d].links.contains(link) ==> number(after, d)
                >= request.sequence)),
{
    part_one(wiring, policies, before, p.told, p.said, d, d);
    own_number_stays(wiring, policies, p.said, p.updates, p.heard, d);
    let bound = number(before, d) + 1;
    assert forall|i: int| 0 <= i < p.requests.len() implies ((
    #[trigger] p.requests[i]).event matches Event::ReceiveRequest { request, .. } && (
    request.destination == d ==> request.sequence <= bound)) by {}
    part_three(wiring, policies, p.heard, p.requests, after, d, d, bound);
}

/// Requests change no route, so what flows afterwards flowed when they were on their way.
proof fn flowed_before<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    d: N,
    heard: Network<N, L, C>,
    after: Network<N, L, C>,
)
    requires
        sound(heard, wiring),
        joined(after, wiring),
        flows(after, wiring, d),
        after.routers.dom() == heard.routers.dom(),
        forall|n: N| #[trigger]
            has(heard, n) ==> {
                &&& same_frame(heard.routers[n], after.routers[n])
                &&& n != d ==> table(heard, d, n) == table(after, d, n)
            },
    ensures
        joined(heard, wiring),
        flows(heard, wiring, d),
{
    assert forall|n: N, l: L| #[trigger]
        heard.routers.contains_key(n) && #[trigger] heard.routers[n].links.contains(l) implies {
        let end = End { node: n, link: l };
        admitted(heard, wiring(end)) && wiring(wiring(end)) == end
    } by {
        assert(has(heard, n));
        assert(after.routers.contains_key(n) && after.routers[n].links.contains(l));
        assert(has(heard, other(wiring, n, l)));
    }
    assert forall|n: N| #[trigger] has(heard, n) && n != d implies (table(
        heard,
        d,
        n,
    ).selected matches Some(route) ==> {
        let m = other(wiring, n, route.link);
        m == d || table(heard, d, m).selected is Some
    }) by {
        assert(has(after, n));
        if let Some(route) = table(heard, d, n).selected {
            assert(is_consistent(heard.routers[n].table(d)));
            assert(heard.routers[n].table(d).reports.contains_key(route.link));
            assert(heard.routers[n].links.contains(route.link));
            assert(has(heard, other(wiring, n, route.link)));
        }
    }
}

proof fn it_arrives<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    d: N,
    before: Network<N, L, C>,
    p: Parts<N, L, C>,
    asking: N,
    sent: OutgoingRequest<N, L>,
)
    requires
        requests_travel(wiring, d, before, p.heard, p.requests),
        has(before, asking),
        before.routers[asking].asks(sent),
        sent.request.destination == d,
    ensures
        ({
            let at = wiring(End { node: asking, link: sent.link });
            p.requests.contains(
                Turn {
                    node: at.node,
                    event: Event::ReceiveRequest { link: at.link, request: sent.request },
                },
            )
        }),
{
    assert(request_arrives(wiring, p.requests, asking, sent));
}

/// If a router without a route needs a number, the destination has it after the round.
pub(crate) proof fn a_request_helps<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    before: Network<N, L, C>,
    after: Network<N, L, C>,
    asking: N,
    l: L,
    sequence: u64,
)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        joined(before, wiring),
        has(before, d),
        round(wiring, policies, d, before, after),
        numbered(before, d),
        limits_suffice(before),
        has(before, asking),
        asking != d,
        before.routers[asking].links.contains(l),
        table(before, d, asking).needs(l, sequence),
        table(after, d, asking).selected is None,
        flows(after, wiring, d),
        other(wiring, asking, l) == d || table(after, d, other(wiring, asking, l)).selected is Some,
    ensures
        number(after, d) >= sequence,
{
    hide(requests_travel);
    a_round(wiring, policies, d, before, after);
    let p = parts(wiring, policies, d, before, after);
    let heard = p.heard;
    assert forall|n: N| #[trigger] has(heard, n) implies {
        &&& same_frame(heard.routers[n], after.routers[n])
        &&& n != d ==> table(heard, d, n) == table(after, d, n)
    } by {
        assert(has(before, n));
        if n != d {
            table_after(wiring, policies, d, before, p, after, n);
        }
    }
    flowed_before(wiring, d, heard, after);
    assert(has(p.said, d) && has(heard, d));
    requests_raise(wiring, policies, d, before, p, after);
    let router = before.routers[asking];
    assert(same_frame(router, heard.routers[asking]));
    let request = Request {
        destination: d,
        sequence,
        forwards: router.limits.request_forwards,
    };
    assert(router.asks(OutgoingRequest { link: l, request }));
    it_arrives(wiring, d, before, p, asking, OutgoingRequest { link: l, request });
    let at = wiring(End { node: asking, link: l });
    assert(has(heard, at.node) && has(heard, asking));
    assert(heard.routers.dom().remove(d).remove(asking).len() + 2 == heard.routers.len());
    a_request_travels(wiring, d, before, p, after, asking, Set::empty(), at, request);
}

// Within a round.

/// No link and no router comes or goes in a round.
pub(crate) proof fn nothing_moves<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    before: Network<N, L, C>,
    now: Network<N, L, C>,
)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        joined(before, wiring),
        in_round(wiring, policies, d, before, now),
    ensures
        sound(now, wiring),
        joined(now, wiring),
        now.routers.dom() == before.routers.dom(),
        forall|n: N| #[trigger] has(before, n) ==> same_frame(before.routers[n], now.routers[n]),
{
    let p = moment_parts(wiring, policies, d, before, now);
    assert forall|n: N, l: L| #[trigger]
        now.routers.contains_key(n) && #[trigger] now.routers[n].links.contains(l) implies {
        let end = End { node: n, link: l };
        admitted(now, wiring(end)) && wiring(wiring(end)) == end
    } by {
        assert(has(before, n));
        assert(before.routers.contains_key(n) && before.routers[n].links.contains(l));
        assert(has(before, other(wiring, n, l)));
    }
}

pub(crate) proof fn moment_parts<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    before: Network<N, L, C>,
    now: Network<N, L, C>,
) -> (p: Parts<N, L, C>)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        in_round(wiring, policies, d, before, now),
    ensures
        plays(wiring, policies, before, p.told, p.said),
        plays(wiring, policies, p.said, p.updates, p.heard),
        plays(wiring, policies, p.heard, p.requests, now),
        forall|i: int| 0 <= i < p.told.len() ==> (#[trigger] p.told[i]).event is Advertise,
        p.updates.len() == 0 || all_advertise(before, p.told),
        only_news(wiring, d, before, p.updates),
        forall|i: int|
            0 <= i < p.requests.len() ==> (#[trigger] p.requests[i]).event is ReceiveRequest,
        sound(p.said, wiring),
        sound(p.heard, wiring),
        sound(now, wiring),
        p.said.routers.dom() == before.routers.dom(),
        p.heard.routers.dom() == before.routers.dom(),
        now.routers.dom() == before.routers.dom(),
        forall|n: N| #[trigger] has(before, n) ==> same_frame(before.routers[n], now.routers[n]),
{
    let (told, said, updates, heard, requests) = choose|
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
            &&& updates.len() == 0 || all_advertise(before, told)
            &&& only_news(wiring, d, before, updates)
            &&& forall|i: int|
                0 <= i < requests.len() ==> (#[trigger] requests[i]).event is ReceiveRequest
        };
    plays_calmly(wiring, policies, before, told, said, d);
    plays_calmly(wiring, policies, said, updates, heard, d);
    plays_calmly(wiring, policies, heard, requests, now, d);
    assert forall|n: N| #[trigger] has(before, n) implies same_frame(
        before.routers[n],
        now.routers[n],
    ) by {
        assert(has(said, n) && has(heard, n));
    }
    Parts { told, said, updates, heard, requests }
}

/// At each moment of a round, a report is the one from before or the new one. Without a let-down
/// the route is there all the time.
pub(crate) proof fn at_each_moment<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    extend: spec_fn(L, C) -> Option<C>,
    d: N,
    before: Network<N, L, C>,
    now: Network<N, L, C>,
    n: N,
)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        joined(before, wiring),
        in_round(wiring, policies, d, before, now),
        has(before, d),
        has(before, n),
        n != d,
    ensures
        forall|l: L|
            {
                ||| #[trigger] report(table(now, d, n), l) is None
                ||| report(table(now, d, n), l) == report(table(before, d, n), l)
                ||| report(table(now, d, n), l) == news(wiring, before, d, n)(l)
            },
        steady(policies(n), extend) && settled(extend, table(before, d, n)) ==> (table(
            before,
            d,
            n,
        ).offer() matches Some(once) ==> table(now, d, n).offer() is Some || exists|l: L| #[trigger]
            let_down(extend, table(before, d, n), news(wiring, before, d, n), once, l)),
{
    let p = moment_parts(wiring, policies, d, before, now);
    let news = news(wiring, before, d, n);
    let (old, said) = (table(before, d, n), table(p.said, d, n));
    assert(has(p.said, n) && has(p.heard, n) && has(p.said, d));
    part_one(wiring, policies, before, p.told, p.said, d, n);
    news_are_brought(wiring, d, before, p.updates, n);
    part_two(wiring, policies, p.said, p.updates, p.heard, d, n, news);
    requests_change_no_table(wiring, policies, p.heard, p.requests, now, d, n);
    assert(forall|l: L| #[trigger] report(said, l) == report(old, l));
    if steady(policies(n), extend) && settled(extend, old) && old.offer() is Some {
        let once = old.offer().unwrap();
        if p.updates.len() == 0 {
            no_turns(wiring, policies, p.said, p.updates, p.heard);
        } else {
            distance_order::<C>();
            total_order::<C>();
            raising_keeps_settled(extend, old, said);
            part_two_keeps(
                wiring,
                policies,
                extend,
                p.said,
                p.updates,
                p.heard,
                d,
                n,
                news,
                once,
            );
            if table(now, d, n).offer() is None {
                let l = choose|l: L| #[trigger] let_down(extend, said, news, once, l);
                assert(let_down(extend, old, news, once, l));
            }
        }
    }
}

/// Before anything happens the round has begun.
pub(crate) proof fn a_round_begins<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    before: Network<N, L, C>,
)
    ensures
        in_round(wiring, policies, d, before, before),
{
    let none: Seq<Turn<N, L, C>> = Seq::empty();
    assert(plays_through(wiring, policies, none, seq![before]));
    assert(plays(wiring, policies, before, none, before));
}

proof fn no_turns<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    before: Network<N, L, C>,
    turns: Seq<Turn<N, L, C>>,
    after: Network<N, L, C>,
)
    requires
        turns.len() == 0,
        plays(wiring, policies, before, turns, after),
    ensures
        after == before,
{
}

} // verus!
