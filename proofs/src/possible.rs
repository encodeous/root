//! Rounds can happen: the conditions of recovery ask for nothing that a network can't do, if each
//! policy gives an answer for every table whose routes fit in a slice.
use crate::network::*;
use crate::recovery::*;
use crate::rounds::*;
use root::model::*;
use root::{Distance, OutgoingRequest, Request, Route, Update};
use vstd::laws_cmp::obeys_cmp;
use vstd::prelude::*;

verus! {

/// The policy has an answer, whatever the reports are.
pub open spec fn always_chooses<N, L, C: Ord>(
    choice: spec_fn(N, Table<L, C>, Table<L, C>) -> bool,
) -> bool {
    forall|d: N, before: Table<L, C>, now: Table<L, C>| #[trigger] can_choose(choice, d, before, now)
}

/// There is an answer for the reports and the promise in `now`, if their routes fit in a slice.
pub open spec fn can_choose<N, L, C: Ord>(
    choice: spec_fn(N, Table<L, C>, Table<L, C>) -> bool,
    d: N,
    before: Table<L, C>,
    now: Table<L, C>,
) -> bool {
    now.reports.len() <= usize::MAX ==> exists|after: Table<L, C>| #[trigger]
        choice(d, before, after) && after.reports == now.reports && after.best_advertised
            == now.best_advertised
}

/// No router has more links than a slice can hold.
pub open spec fn links_fit<N, L, C>(network: Network<N, L, C>) -> bool {
    forall|n: N| #[trigger]
        network.routers.contains_key(n) ==> network.routers[n].links.len() <= usize::MAX
}

/// All that a steady policy may do, if `extend` keeps the order.
pub open spec fn any_steady<N, L, C: Ord>(extend: spec_fn(L, C) -> Option<C>) -> spec_fn(
    N,
    Table<L, C>,
    Table<L, C>,
) -> bool {
    |destination, before, after| chooses_steadily(extend, before, after)
}

/// The routes over these links.
proof fn list_of<L, C>(links: Set<L>, route_at: spec_fn(L) -> Route<L, C>) -> (list: Seq<
    Route<L, C>,
>)
    requires
        forall|l: L| (#[trigger] route_at(l)).link == l,
    ensures
        list.no_duplicates(),
        forall|route: Route<L, C>| #[trigger]
            list.contains(route) <==> links.contains(route.link) && route == route_at(route.link),
{
    let names = links.to_seq();
    let list = names.map_values(route_at);
    links.lemma_to_seq_to_set_id();
    links.lemma_to_seq_no_duplicates();
    names.to_set_ensures();
    assert forall|route: Route<L, C>| #[trigger] list.contains(route) <==> links.contains(
        route.link,
    ) && route == route_at(route.link) by {
        if list.contains(route) {
            assert(names.contains(names[list.index_of(route)]));
        }
        if links.contains(route.link) && route == route_at(route.link) {
            assert(names.contains(route.link));
            assert(list[names.index_of(route.link)] == route);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < list.len() implies list[i] != list[j] by {
        assert(list[i].link == names[i] && list[j].link == names[j]);
    }
    list
}

/// There always is something that it may do: keep the current route, or take any.
pub proof fn steady_can_choose<N, L, C: Ord>(
    extend: spec_fn(L, C) -> Option<C>,
    d: N,
    before: Table<L, C>,
    now: Table<L, C>,
)
    requires
        obeys_cmp::<C>(),
    ensures
        can_choose(any_steady::<N, L, C>(extend), d, before, now),
{
    crate::order::total_order::<C>();
    let answers = answers_of(extend, now.reports);
    let route_at = |l: L|
        Route {
            link: l,
            sequence: now.reports[l].distance.sequence,
            reported: now.reports[l].distance.cost,
            cost: answers[l].unwrap(),
        };
    let fits = |l: L| answers[l] is Some && now.selectable(answers, route_at(l));
    let selected = if before.selected matches Some(old) && now.reports.contains_key(old.link) && fits(
        old.link,
    ) {
        Some(route_at(before.selected.unwrap().link))
    } else if exists|l: L| now.reports.contains_key(l) && #[trigger] fits(l) {
        Some(route_at(choose|l: L| now.reports.contains_key(l) && #[trigger] fits(l)))
    } else {
        None
    };
    let chosen = Table { selected, ..now };
    let links = now.reports.dom();
    let hops = list_of(links.filter(|l: L| chosen.safe(answers, route_at(l))), route_at);
    let blocked = list_of(links.filter(|l: L| chosen.is_blocked(answers, route_at(l))), route_at);
    let after = Table { hops, blocked, ..chosen };
    assert forall|route: Route<L, C>| chosen.extended(answers, route) implies #[trigger] route_at(
        route.link,
    ) == route by {}
    assert(answers_of(extend, after.reports) == answers);
    assert forall|route: Route<L, C>| #[trigger] after.selectable(answers, route) implies {
        &&& after.selected is Some
        &&& before.selected matches Some(current) ==> current.link == route.link ==> !less(
            route.cost,
            after.selected.unwrap().cost,
        )
    } by {
        assert(route == route_at(route.link));
        assert(now.selectable(answers, route));
        assert(fits(route.link));
    }
    let choice = any_steady::<N, L, C>(extend);
    assert(choice(d, before, after));
}

/// A turn that a caller may take at any time, as far as links are concerned.
spec fn may_come<N, L, C>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    turn: Turn<N, L, C>,
) -> bool {
    &&& network.routers.contains_key(turn.node)
    &&& genuine(network, wiring, turn.node, turn.event)
    &&& !(turn.event is AddLink)
    &&& !(turn.event is RemoveLink)
}

/// A router always gets through a call.
proof fn a_turn_can_happen<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    before: Network<N, L, C>,
    turn: Turn<N, L, C>,
) -> (after: Network<N, L, C>)
    requires
        sound(before, wiring),
        links_fit(before),
        may_come(before, wiring, turn),
        always_chooses(policies(turn.node)),
        forall|d: N, old: Table<L, C>, new: Table<L, C>| #[trigger]
            policies(turn.node)(d, old, new) ==> is_consistent(new),
    ensures
        takes_turn(wiring, policies, before, turn, after),
{
    let Turn { node, event } = turn;
    let old = before.routers[node];
    let choice = policies(node);
    let next = |d: N|
        if old.touches(event, d) {
            choose|t: Table<L, C>| table_step(d, old.table(d), event, t, choice)
        } else {
            old.table(d)
        };
    assert forall|d: N| old.touches(event, d) implies table_step(
        d,
        old.table(d),
        event,
        #[trigger] next(d),
        choice,
    ) by {
        let now = Table {
            reports: old.table(d).next_reports(event),
            best_advertised: if event is Advertise {
                best(old.table(d).best_advertised, old.table(d).offer())
            } else {
                old.table(d).best_advertised
            },
            ..old.table(d)
        };
        if old.table(d).reconsiders(event) {
            assert(now.reports.dom().subset_of(old.links));
            vstd::set_lib::lemma_len_subset(now.reports.dom(), old.links);
            assert(can_choose(choice, d, old.table(d), now));
            let after = choose|after: Table<L, C>| #[trigger]
                choice(d, old.table(d), after) && after.reports == now.reports
                    && after.best_advertised == now.best_advertised;
            assert(table_step(d, old.table(d), event, after, choice));
        } else {
            assert(table_step(d, old.table(d), event, now, choice));
        }
    }
    let known = match event {
        Event::ReceiveUpdate { link, update, .. } if old.accepts(link, update) =>
            old.tables.dom().insert(update.destination),
        _ => old.tables.dom(),
    };
    let tables = Map::new(known.filter(|d: N| next(d).is_remembered()), next);
    let new = State {
        links: old.next_links(event),
        sequence: old.next_sequence(event),
        tables,
        ..old
    };
    assert forall|d: N| #[trigger] new.table(d) == next(d) by {
        if !next(d).is_remembered() {
            assert(is_consistent(old.table(d)));
            assert(old.touches(event, d) ==> next(d) == old.table(d) || choice(
                d,
                old.table(d),
                next(d),
            ));
            assert(is_consistent(next(d)));
            forgetting_loses_nothing(next(d), choose|answers: Answers<L, C>| #[trigger]
                next(d).consistent(answers));
        }
    }
    assert(step(old, event, new, choice));
    assert(step(old, event, new, any_choice()));
    let after = with_turn(before, node, event, new);
    assert(takes_turn(wiring, policies, before, turn, after));
    after
}

/// Turns that may come can come one after the other.
proof fn turns_can_happen<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    before: Network<N, L, C>,
    turns: Seq<Turn<N, L, C>>,
) -> (after: Network<N, L, C>)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        forall|i: int| 0 <= i < turns.len() ==> may_come(before, wiring, #[trigger] turns[i]),
        all_can_choose(policies),
        links_fit(before),
    ensures
        plays(wiring, policies, before, turns, after),
        after.routers.dom() == before.routers.dom(),
        forall|m: Sent<N, L, C>| #[trigger] before.sent.contains(m) ==> after.sent.contains(m),
    decreases turns.len(),
{
    if turns.len() == 0 {
        assert(plays_through(wiring, policies, turns, seq![before]));
        before
    } else {
        let rest = turns.drop_last();
        assert(forall|i: int| 0 <= i < rest.len() ==> #[trigger] rest[i] == turns[i]);
        let middle = turns_can_happen(wiring, policies, before, rest);
        let last = turns[turns.len() - 1];
        plays_calmly(wiring, policies, before, rest, middle, last.node);
        assert(forall|n: N| #[trigger] middle.routers.contains_key(n) ==> has(before, n));
        assert(may_come(middle, wiring, last));
        assert(always_chooses(policies(last.node)));
        let after = a_turn_can_happen(wiring, policies, middle, last);
        let start = choose|run: Seq<Network<N, L, C>>| #[trigger]
            plays_through(wiring, policies, rest, run) && run.first() == before && run.last()
                == middle;
        let run = start.push(after);
        assert forall|i: int| 0 <= i < turns.len() implies takes_turn(
            wiring,
            policies,
            run[i],
            #[trigger] turns[i],
            run[i + 1],
        ) by {
            if i < rest.len() {
                assert(takes_turn(wiring, policies, start[i], rest[i], start[i + 1]));
            }
        }
        assert(plays_through(wiring, policies, turns, run));
        assert(after.routers.dom() =~= middle.routers.dom());
        after
    }
}

pub open spec fn all_can_choose<N, L, C: Ord>(policies: Policies<N, L, C>) -> bool {
    forall|n: N| #[trigger] always_chooses(policies(n)) && forall|
        d: N,
        old: Table<L, C>,
        new: Table<L, C>,
    | #[trigger] policies(n)(d, old, new) ==> is_consistent(new)
}

/// All ends of links in these routers.
proof fn ends_of<N, L, C: Ord>(network: Network<N, L, C>, nodes: Set<N>) -> (ends: Seq<End<N, L>>)
    requires
        nodes.subset_of(network.routers.dom()),
    ensures
        forall|end: End<N, L>| #[trigger]
            ends.contains(end) <==> nodes.contains(end.node)
                && network.routers[end.node].links.contains(end.link),
    decreases nodes.len(),
{
    if nodes.is_empty() {
        Seq::empty()
    } else {
        let n = nodes.choose();
        let rest = ends_of(network, nodes.remove(n));
        let links = network.routers[n].links.to_seq();
        network.routers[n].links.lemma_to_seq_to_set_id();
        links.to_set_ensures();
        let mine = links.map_values(|link: L| End { node: n, link });
        let ends = mine + rest;
        assert forall|end: End<N, L>| #[trigger] ends.contains(end) <==> nodes.contains(end.node)
            && network.routers[end.node].links.contains(end.link) by {
            if ends.contains(end) {
                let i = ends.index_of(end);
                if i < mine.len() {
                    assert(links.contains(links[i]));
                } else {
                    assert(rest.contains(rest[i - mine.len()]));
                }
            }
            if nodes.contains(end.node) && network.routers[end.node].links.contains(end.link) {
                if end.node == n {
                    assert(links.contains(end.link));
                    assert(ends[links.index_of(end.link)] == end);
                } else {
                    assert(rest.contains(end));
                    assert(ends[mine.len() + rest.index_of(end)] == end);
                }
            }
        }
        ends
    }
}

/// What a router says about `d` is on its way as soon as it has advertised.
proof fn what_is_told_is_sent<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    before: Network<N, L, C>,
    told: Seq<Turn<N, L, C>>,
    said: Network<N, L, C>,
    d: N,
    from: End<N, L>,
    distance: Distance<C>,
)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        plays(wiring, policies, before, told, said),
        forall|i: int| 0 <= i < told.len() ==> (#[trigger] told[i]).event is Advertise,
        exists|i: int| 0 <= i < told.len() && (#[trigger] told[i]).node == from.node,
        admitted(before, from),
        before.routers[from.node].sends(Update { destination: d, distance: Some(distance) }),
    ensures
        said.sent.contains(Sent { from, destination: d, distance }),
    decreases told.len(),
{
    let rest = told.drop_last();
    let middle = last_turn(wiring, policies, before, told, said);
    assert(forall|i: int| 0 <= i < rest.len() ==> #[trigger] rest[i] == told[i]);
    if exists|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).node == from.node {
        what_is_told_is_sent(wiring, policies, before, rest, middle, d, from, distance);
    } else {
        let i = choose|i: int| 0 <= i < told.len() && (#[trigger] told[i]).node == from.node;
        assert(i < rest.len() ==> rest[i] == told[i]);
        let n = from.node;
        assert(has(before, n));
        plays_calmly(wiring, policies, before, rest, middle, d);
        part_one(wiring, policies, before, rest, middle, d, n);
        assert(has(middle, n));
        let router = middle.routers[n];
        assert(before.routers[n].node == n);
        if n != d {
            assert(before.routers[n].tables.contains_key(d));
            assert(before.routers[n].table(d).offer() is Some);
            assert(router.table(d).offer() is Some);
            assert(router.tables.contains_key(d));
        }
        assert(router.sends(Update { destination: d, distance: Some(distance) }));
        assert(leaves(router, told.last().event, Sent { from, destination: d, distance }));
    }
}

/// The turns in which a request arrives, first at this end and then wherever it is passed on to.
spec fn way_of<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    heard: Network<N, L, C>,
    node: N,
    sent: OutgoingRequest<N, L>,
    more: nat,
) -> Seq<Turn<N, L, C>>
    decreases more,
{
    let at = wiring(End { node, link: sent.link });
    let turn = Turn {
        node: at.node,
        event: Event::ReceiveRequest { link: at.link, request: sent.request },
    };
    let rest = match heard.routers[at.node].passes_on(at.link, sent.request) {
        Some(next) if more > 0 => way_of(wiring, heard, at.node, next, (more - 1) as nat),
        _ => Seq::empty(),
    };
    seq![turn] + rest
}

proof fn a_way_is_whole<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    heard: Network<N, L, C>,
    node: N,
    sent: OutgoingRequest<N, L>,
    more: nat,
)
    requires
        sound(heard, wiring),
        joined(heard, wiring),
        has(heard, node),
        heard.routers[node].links.contains(sent.link),
        sent.request.forwards <= more,
    ensures
        ({
            let way = way_of(wiring, heard, node, sent, more);
            &&& request_arrives(wiring, way, node, sent)
            &&& forall|i: int|
                0 <= i < way.len() ==> {
                    &&& has(heard, (#[trigger] way[i]).node)
                    &&& way[i].event matches Event::ReceiveRequest { link, request } && {
                        &&& request.destination == sent.request.destination
                        &&& request.sequence == sent.request.sequence
                        &&& heard.routers[way[i].node].passes_on(link, request) matches Some(next)
                            ==> request_arrives(wiring, way, way[i].node, next)
                    }
                }
        }),
    decreases more,
{
    let end = End { node, link: sent.link };
    let at = wiring(end);
    let way = way_of(wiring, heard, node, sent, more);
    assert(admitted(heard, at));
    assert(way[0] == (Turn {
        node: at.node,
        event: Event::<N, L, C>::ReceiveRequest { link: at.link, request: sent.request },
    }));
    if let Some(next) = heard.routers[at.node].passes_on(at.link, sent.request) {
        let d = sent.request.destination;
        let t = heard.routers[at.node].table(d);
        assert(is_consistent(t));
        a_request_goes_on(heard.routers[at.node], at.link, sent.request);
        a_way_is_whole(wiring, heard, at.node, next, (more - 1) as nat);
        let rest = way_of(wiring, heard, at.node, next, (more - 1) as nat);
        assert(way =~= seq![way[0]] + rest);
        assert forall|n: N, out: OutgoingRequest<N, L>| #[trigger]
            request_arrives(wiring, rest, n, out) implies request_arrives(wiring, way, n, out) by {
            let there = wiring(End { node: n, link: out.link });
            let i = choose|i: int|
                0 <= i < rest.len() && #[trigger] rest[i] == (Turn {
                    node: there.node,
                    event: Event::<N, L, C>::ReceiveRequest {
                        link: there.link,
                        request: out.request,
                    },
                });
            assert(way[i + 1] == rest[i]);
        }
        assert forall|i: int| 0 <= i < way.len() implies {
            &&& has(heard, (#[trigger] way[i]).node)
            &&& way[i].event matches Event::ReceiveRequest { link, request } && {
                &&& request.destination == sent.request.destination
                &&& request.sequence == sent.request.sequence
                &&& heard.routers[way[i].node].passes_on(link, request) matches Some(next)
                    ==> request_arrives(wiring, way, way[i].node, next)
            }
        } by {
            if i > 0 {
                assert(way[i] == rest[i - 1]);
            }
        }
    } else {
        assert(way =~= seq![way[0]]);
    }
}

/// All ways of the requests that go out at these ends.
proof fn all_ways<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    before: Network<N, L, C>,
    heard: Network<N, L, C>,
    d: N,
    ends: Seq<End<N, L>>,
) -> (requests: Seq<Turn<N, L, C>>)
    requires
        sound(heard, wiring),
        joined(heard, wiring),
        before.routers.dom() == heard.routers.dom(),
        forall|i: int|
            0 <= i < ends.len() ==> has(before, (#[trigger] ends[i]).node)
                && heard.routers[ends[i].node].links.contains(ends[i].link),
    ensures
        forall|end: End<N, L>, sent: OutgoingRequest<N, L>| #[trigger]
            ends.contains(end) && #[trigger] before.routers[end.node].asks(sent) && sent.link
                == end.link && sent.request.destination == d ==> request_arrives(
                wiring,
                requests,
                end.node,
                sent,
            ),
        forall|i: int|
            0 <= i < requests.len() ==> {
                &&& has(heard, (#[trigger] requests[i]).node)
                &&& requests[i].event matches Event::ReceiveRequest { link, request } && {
                    &&& heard.routers[requests[i].node].passes_on(link, request) matches Some(next)
                        ==> request_arrives(wiring, requests, requests[i].node, next)
                    &&& exists|n: N, sent: OutgoingRequest<N, L>|
                        before.routers.contains_key(n) && #[trigger] before.routers[n].asks(sent)
                            && sent.request.destination == d && sent.request.sequence
                            == request.sequence
                }
            },
    decreases ends.len(),
{
    if ends.len() == 0 {
        Seq::empty()
    } else {
        let rest = ends.drop_last();
        let end = ends[ends.len() - 1];
        assert(forall|i: int| 0 <= i < rest.len() ==> #[trigger] rest[i] == ends[i]);
        let others = all_ways(wiring, before, heard, d, rest);
        let router = before.routers[end.node];
        let sent = OutgoingRequest {
            link: end.link,
            request: Request {
                destination: d,
                sequence: (router.tables[d].best_advertised.unwrap().sequence + 1) as u64,
                forwards: router.limits.request_forwards,
            },
        };
        let way = if router.asks(sent) {
            way_of(wiring, heard, end.node, sent, sent.request.forwards as nat)
        } else {
            Seq::empty()
        };
        if router.asks(sent) {
            a_way_is_whole(wiring, heard, end.node, sent, sent.request.forwards as nat);
        }
        let all = others + way;
        assert forall|n: N, out: OutgoingRequest<N, L>| #[trigger]
            request_arrives(wiring, others, n, out) || #[trigger] request_arrives(
                wiring,
                way,
                n,
                out,
            ) implies request_arrives(wiring, all, n, out) by {
            arrives_in_both(wiring, others, way, n, out);
        }
        assert forall|e: End<N, L>, out: OutgoingRequest<N, L>| #[trigger]
            ends.contains(e) && #[trigger] before.routers[e.node].asks(out) && out.link == e.link
                && out.request.destination == d implies request_arrives(
            wiring,
            all,
            e.node,
            out,
        ) by {
            let i = ends.index_of(e);
            if i < rest.len() {
                assert(rest.contains(rest[i]));
                assert(request_arrives(wiring, others, e.node, out));
            } else {
                assert(out == sent);
                assert(request_arrives(wiring, way, e.node, out));
            }
            arrives_in_both(wiring, others, way, e.node, out);
        }
        assert forall|i: int| 0 <= i < all.len() implies {
            &&& has(heard, (#[trigger] all[i]).node)
            &&& all[i].event matches Event::ReceiveRequest { link, request } && {
                &&& heard.routers[all[i].node].passes_on(link, request) matches Some(next)
                    ==> request_arrives(wiring, all, all[i].node, next)
                &&& exists|n: N, sent: OutgoingRequest<N, L>|
                    before.routers.contains_key(n) && #[trigger] before.routers[n].asks(sent)
                        && sent.request.destination == d && sent.request.sequence
                        == request.sequence
            }
        } by {
            let part = if i < others.len() {
                others[i]
            } else {
                way[i - others.len()]
            };
            assert(all[i] == part);
            assert(has(before, end.node));
            if let Event::ReceiveRequest { link, request } = part.event {
                if let Some(next) = heard.routers[part.node].passes_on(link, request) {
                    arrives_in_both(wiring, others, way, part.node, next);
                }
            }
        }
        all
    }
}

proof fn arrives_in_both<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    a: Seq<Turn<N, L, C>>,
    b: Seq<Turn<N, L, C>>,
    n: N,
    sent: OutgoingRequest<N, L>,
)
    ensures
        request_arrives(wiring, a, n, sent) || request_arrives(wiring, b, n, sent)
            ==> request_arrives(wiring, a + b, n, sent),
{
    let at = wiring(End { node: n, link: sent.link });
    let turn = Turn {
        node: at.node,
        event: Event::<N, L, C>::ReceiveRequest { link: at.link, request: sent.request },
    };
    let all = a + b;
    if request_arrives(wiring, a, n, sent) {
        let i = choose|i: int| 0 <= i < a.len() && #[trigger] a[i] == turn;
        assert(all[i] == turn);
    } else if request_arrives(wiring, b, n, sent) {
        let i = choose|i: int| 0 <= i < b.len() && #[trigger] b[i] == turn;
        assert(all[a.len() + i] == turn);
    }
}

proof fn all_can_advertise<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    before: Network<N, L, C>,
) -> (r: (Seq<Turn<N, L, C>>, Network<N, L, C>))
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        all_can_choose(policies),
        links_fit(before),
    ensures
        all_advertise(before, r.0),
        plays(wiring, policies, before, r.0, r.1),
{
    let nodes = before.routers.dom().to_seq();
    before.routers.dom().lemma_to_seq_to_set_id();
    nodes.to_set_ensures();
    let told = nodes.map_values(|node: N| Turn { node, event: Event::<N, L, C>::Advertise });
    assert forall|i: int| 0 <= i < told.len() implies may_come(before, wiring, #[trigger] told[i]) by {
        assert(nodes.contains(nodes[i]));
    }
    assert forall|n: N| #[trigger] before.routers.contains_key(n) implies exists|i: int|
        0 <= i < told.len() && (#[trigger] told[i]).node == n by {
        assert(nodes.contains(n));
        assert(told[nodes.index_of(n)].node == n);
    }
    (told, turns_can_happen(wiring, policies, before, told))
}

/// The update about `d` that comes to this end.
spec fn news_at<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    d: N,
    before: Network<N, L, C>,
    end: End<N, L>,
) -> Update<N, C> {
    Update { destination: d, distance: offer(before, d, wiring(end).node) }
}

proof fn all_can_hear<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    before: Network<N, L, C>,
    told: Seq<Turn<N, L, C>>,
    said: Network<N, L, C>,
) -> (r: (Seq<Turn<N, L, C>>, Network<N, L, C>))
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        all_can_choose(policies),
        sound(said, wiring),
        links_fit(said),
        all_advertise(before, told),
        plays(wiring, policies, before, told, said),
        said.routers.dom() == before.routers.dom(),
    ensures
        only_news(wiring, d, before, r.0),
        all_news(wiring, d, before, r.0),
        plays(wiring, policies, said, r.0, r.1),
{
    let ends = ends_of(before, before.routers.dom());
    let is_news = |end: End<N, L>| is_told(before, wiring, end, news_at(wiring, d, before, end));
    let there = ends.filter(is_news);
    let turn_at = |end: End<N, L>|
        Turn {
            node: end.node,
            event: Event::ReceiveUpdate {
                link: end.link,
                update: news_at(wiring, d, before, end),
                expires_at: u64::MAX,
            },
        };
    let updates = there.map_values(turn_at);
    assert forall|i: int| 0 <= i < updates.len() implies is_news(#[trigger] there[i])
        && ends.contains(there[i]) by {
        assert(there.contains(there[i]));
        ends.lemma_filter_contains_rev(is_news, there[i]);
    }
    assert forall|i: int| 0 <= i < updates.len() implies may_come(said, wiring, #[trigger] updates[i]) by {
        let end = there[i];
        assert(is_news(end) && ends.contains(end));
        assert(end == End { node: end.node, link: end.link });
        if let Some(distance) = news_at(wiring, d, before, end).distance {
            let from = wiring(end);
            assert(before.routers.contains_key(from.node));
            what_is_told_is_sent(wiring, policies, before, told, said, d, from, distance);
        }
    }
    assert(only_news(wiring, d, before, updates)) by {
        assert forall|i: int| 0 <= i < updates.len() implies is_told(
            before,
            wiring,
            End { node: (#[trigger] updates[i]).node, link: there[i].link },
            news_at(wiring, d, before, there[i]),
        ) by {
            assert(is_news(there[i]));
            assert(there[i] == End { node: there[i].node, link: there[i].link });
        }
    }
    assert forall|at: End<N, L>, update: Update<N, C>|
        admitted(before, at) && update.destination == d && #[trigger] is_told(
            before,
            wiring,
            at,
            update,
        ) implies arrives_at(updates, at, update) by {
        let m = wiring(at).node;
        assert(has(before, m) && before.routers[m].node == m);
        assert(update == news_at(wiring, d, before, at));
        assert(ends.contains(at));
        assert(is_news(at));
        ends.lemma_filter_contains(is_news, ends.index_of(at));
        assert(updates[there.index_of(at)].node == at.node);
    }
    (updates, turns_can_happen(wiring, policies, said, updates))
}

proof fn all_can_ask<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    before: Network<N, L, C>,
    heard: Network<N, L, C>,
) -> (r: (Seq<Turn<N, L, C>>, Network<N, L, C>))
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        sound(heard, wiring),
        joined(heard, wiring),
        all_can_choose(policies),
        links_fit(heard),
        heard.routers.dom() == before.routers.dom(),
        forall|n: N| #[trigger] has(before, n) ==> same_frame(before.routers[n], heard.routers[n]),
    ensures
        requests_travel(wiring, d, before, heard, r.0),
        plays(wiring, policies, heard, r.0, r.1),
        forall|i: int| 0 <= i < r.0.len() ==> (#[trigger] r.0[i]).event is ReceiveRequest,
{
    let ends = ends_of(before, before.routers.dom());
    assert forall|i: int| 0 <= i < ends.len() implies has(before, (#[trigger] ends[i]).node)
        && heard.routers[ends[i].node].links.contains(ends[i].link) by {
        assert(ends.contains(ends[i]));
        assert(has(before, ends[i].node));
    }
    let requests = all_ways(wiring, before, heard, d, ends);
    assert forall|n: N, sent: OutgoingRequest<N, L>| #[trigger]
        before.routers.contains_key(n) && #[trigger] before.routers[n].asks(sent)
            && sent.request.destination == d implies request_arrives(
        wiring,
        requests,
        n,
        sent,
    ) by {
        let t = before.routers[n].table(d);
        assert(is_consistent(t));
        assert(forall|i: int|
            0 <= i < t.blocked.len() ==> t.blocked.contains(#[trigger] t.blocked[i]));
        assert(t.reports.contains_key(sent.link));
        assert(ends.contains(End { node: n, link: sent.link }));
    }
    assert forall|i: int| 0 <= i < requests.len() implies may_come(
        heard,
        wiring,
        #[trigger] requests[i],
    ) by {
        assert(has(heard, requests[i].node));
    }
    (requests, turns_can_happen(wiring, policies, heard, requests))
}

proof fn one_more_round<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    before: Network<N, L, C>,
) -> (after: Network<N, L, C>)
    requires
        obeys_cmp::<C>(),
        sound(before, wiring),
        joined(before, wiring),
        all_can_choose(policies),
        links_fit(before),
    ensures
        round(wiring, policies, d, before, after),
        sound(after, wiring),
        joined(after, wiring),
        links_fit(after),
{
    hide(requests_travel);
    let (told, said) = all_can_advertise(wiring, policies, before);
    plays_calmly(wiring, policies, before, told, said, d);
    stay_joined(wiring, before, said);
    let (updates, heard) = all_can_hear(wiring, policies, d, before, told, said);
    plays_calmly(wiring, policies, said, updates, heard, d);
    assert forall|n: N| #[trigger] has(before, n) implies same_frame(
        before.routers[n],
        heard.routers[n],
    ) by {
        assert(has(said, n));
    }
    stay_joined(wiring, before, heard);
    let (requests, after) = all_can_ask(wiring, policies, d, before, heard);
    plays_calmly(wiring, policies, heard, requests, after, d);
    stay_joined(wiring, heard, after);
    after
}

proof fn stay_joined<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    before: Network<N, L, C>,
    after: Network<N, L, C>,
)
    requires
        joined(before, wiring),
        after.routers.dom() == before.routers.dom(),
        forall|n: N| #[trigger] has(before, n) ==> same_frame(before.routers[n], after.routers[n]),
    ensures
        joined(after, wiring),
        links_fit(before) ==> links_fit(after),
{
    assert(forall|n: N| #[trigger] after.routers.contains_key(n) ==> has(before, n));
    assert forall|n: N, l: L| #[trigger]
        after.routers.contains_key(n) && #[trigger] after.routers[n].links.contains(l) implies {
        let end = End { node: n, link: l };
        admitted(after, wiring(end)) && wiring(wiring(end)) == end
    } by {
        assert(has(before, n));
        assert(before.routers.contains_key(n) && before.routers[n].links.contains(l));
        assert(has(before, other(wiring, n, l)));
    }
}

/// After any run in which both ends of each link have it, as many rounds as one likes can follow.
pub proof fn rounds_can_happen<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    history: Seq<Network<N, L, C>>,
    count: nat,
) -> (moments: Seq<Network<N, L, C>>)
    requires
        obeys_cmp::<C>(),
        is_run(wiring, history),
        joined(history.last(), wiring),
        all_can_choose(policies),
        links_fit(history.last()),
    ensures
        stands_still(wiring, policies, d, history, moments),
        moments.len() == count + 1,
{
    history_is_sound(wiring, history, d, history.len() - 1);
    more_rounds(wiring, policies, d, history.last(), count)
}

proof fn more_rounds<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    start: Network<N, L, C>,
    count: nat,
) -> (moments: Seq<Network<N, L, C>>)
    requires
        obeys_cmp::<C>(),
        sound(start, wiring),
        joined(start, wiring),
        all_can_choose(policies),
        links_fit(start),
    ensures
        moments.len() == count + 1,
        moments[0] == start,
        sound(moments.last(), wiring),
        joined(moments.last(), wiring),
        links_fit(moments.last()),
        forall|k: int|
            0 <= k < moments.len() - 1 ==> round(
                wiring,
                policies,
                d,
                #[trigger] moments[k],
                moments[k + 1],
            ),
    decreases count,
{
    if count == 0 {
        seq![start]
    } else {
        let first = more_rounds(wiring, policies, d, start, (count - 1) as nat);
        let next = one_more_round(wiring, policies, d, first.last());
        first.push(next)
    }
}

} // verus!
