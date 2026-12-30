//! How offers settle from round to round.
//!
//! The main step is [`chain`]: whatever goes on from an offer to the offer that it was made of
//! can't go on for long, since each router on the way back has promised more than the one before.
use crate::loop_free::hop_improves;
use crate::network::*;
use crate::order::*;
use crate::recovery::*;
use crate::rounds::*;
use root::model::*;
use root::{Distance, Route};
use vstd::laws_cmp::obeys_cmp;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn rolls<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
) -> bool {
    &&& moments.len() > 0
    &&& sound(moments[0], wiring)
    &&& joined(moments[0], wiring)
    &&& has(moments[0], d)
    &&& forall|k: int|
        0 <= k < moments.len() - 1 ==> round(
            wiring,
            policies,
            d,
            #[trigger] moments[k],
            moments[k + 1],
        )
}

/// What stays the same, and what only grows.
pub(crate) proof fn at_moment<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    k: int,
)
    requires
        obeys_cmp::<C>(),
        rolls(wiring, policies, d, moments),
        0 <= k < moments.len(),
    ensures
        sound(moments[k], wiring),
        joined(moments[k], wiring),
        moments[k].routers.dom() == moments[0].routers.dom(),
        has(moments[k], d),
        forall|n: N| #[trigger]
            has(moments[k], n) ==> same_frame(moments[0].routers[n], moments[k].routers[n]),
        number(moments[k], d) >= number(moments[0], d),
        numbered(moments[0], d) ==> numbered(moments[k], d) && number(moments[k], d) <= number(
            moments[0],
            d,
        ) + k,
        limits_suffice(moments[0]) ==> limits_suffice(moments[k]),
        k > 0 ==> passed(wiring, d, moments[k - 1], moments[k]),
        k > 0 ==> number(moments[k], d) >= number(moments[k - 1], d),
    decreases k,
{
    if k > 0 {
        at_moment(wiring, policies, d, moments, k - 1);
        assert(round(wiring, policies, d, moments[k - 1], moments[k - 1 + 1]));
        a_round(wiring, policies, d, moments[k - 1], moments[k]);
        assert forall|n: N| #[trigger] has(moments[k], n) implies same_frame(
            moments[0].routers[n],
            moments[k].routers[n],
        ) by {
            assert(has(moments[k - 1], n));
        }
    }
    assert(forall|n: N| #[trigger]
        moments[k].routers.contains_key(n) ==> has(moments[k], n) && has(moments[0], n));
}

/// The number only grows.
pub(crate) proof fn number_grows<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    i: int,
    k: int,
)
    requires
        obeys_cmp::<C>(),
        rolls(wiring, policies, d, moments),
        0 <= i <= k < moments.len(),
    ensures
        number(moments[i], d) <= number(moments[k], d),
    decreases k,
{
    if i < k {
        number_grows(wiring, policies, d, moments, i, k - 1);
        at_moment(wiring, policies, d, moments, k);
    }
}

/// A property of offers that goes on: whoever has it now got the offer from a neighbour that had
/// it one round ago.
pub(crate) open spec fn goes_on<N, L, C: Ord>(
    d: N,
    moments: Seq<Network<N, L, C>>,
    start: int,
    bad: spec_fn(int, N) -> bool,
) -> bool {
    &&& forall|t: int, n: N| #[trigger]
        bad(t, n) ==> {
            &&& has(moments[t], n)
            &&& n != d
            &&& offer(moments[t], d, n) is Some
        }
    &&& forall|t: int, n: N|
        start < t < moments.len() && #[trigger] bad(t, n) ==> exists|m: N| #[trigger]
            bad(t - 1, m) && {
                let from = offer(moments[t - 1], d, m).unwrap();
                &&& better(from, offer(moments[t], d, n).unwrap())
                &&& beats(from, promised(moments[t], d, n))
            }
}

/// After `k` rounds there are `k` others that have promised at least as much.
proof fn chain<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    start: int,
    bad: spec_fn(int, N) -> bool,
    k: nat,
    n: N,
) -> (others: Set<N>)
    requires
        obeys_cmp::<C>(),
        rolls(wiring, policies, d, moments),
        goes_on(d, moments, start, bad),
        0 <= start,
        start + k < moments.len(),
        bad(start + k, n),
    ensures
        others.len() == k,
        others.subset_of(moments[0].routers.dom().remove(d).remove(n)),
        forall|x: N| #[trigger]
            others.contains(x) ==> covers(
                promised(moments[start + k], d, x),
                offer(moments[start + k], d, n).unwrap(),
            ),
    decreases k,
{
    if k == 0 {
        Set::empty()
    } else {
        distance_order::<C>();
        let t = start + k;
        let m = choose|m: N| #[trigger]
            bad(t - 1, m) && {
                let from = offer(moments[t - 1], d, m).unwrap();
                &&& better(from, offer(moments[t], d, n).unwrap())
                &&& beats(from, promised(moments[t], d, n))
            };
        let from = offer(moments[t - 1], d, m).unwrap();
        let others = chain(wiring, policies, d, moments, start, bad, (k - 1) as nat, m);
        at_moment(wiring, policies, d, moments, t);
        at_moment(wiring, policies, d, moments, t - 1);
        let more = others.insert(m);
        assert forall|x: N| #[trigger] more.contains(x) implies covers(
            promised(moments[t], d, x),
            from,
        ) && has(moments[t - 1], x) && x != d by {
            assert(x == m || moments[0].routers.dom().contains(x));
            assert(has(moments[t - 1], x));
            assert(table_passed(wiring, d, moments[t - 1], moments[t], x));
        }
        assert(!more.contains(n));
        more
    }
}

/// So it is over after as many rounds as there are other routers.
pub(crate) proof fn it_is_over<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    start: int,
    bad: spec_fn(int, N) -> bool,
    t: int,
    n: N,
)
    requires
        obeys_cmp::<C>(),
        rolls(wiring, policies, d, moments),
        goes_on(d, moments, start, bad),
        0 <= start,
        start + moments[0].routers.len() <= t + 1,
        t < moments.len(),
    ensures
        !bad(t, n),
{
    if bad(t, n) {
        // It is as bad when seen from any later start.
        let late = t - moments[0].routers.len() + 1;
        at_moment(wiring, policies, d, moments, t);
        let others = chain(
            wiring,
            policies,
            d,
            moments,
            late,
            bad,
            (t - late) as nat,
            n,
        );
        let room = moments[0].routers.dom().remove(d).remove(n);
        vstd::set_lib::lemma_len_subset(others, room);
        assert(moments[0].routers.dom().contains(n));
        assert(room.len() + 2 == moments[0].routers.len());
    }
}

// Withdrawal.

pub(crate) open spec fn cut_off<N, L, C>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    d: N,
    n: N,
) -> bool {
    forall|links: nat| !connected(network, wiring, d, n, links)
}

/// A neighbour of a router that is cut off is cut off as well.
proof fn cut_off_together<N, L, C>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    d: N,
    n: N,
    l: L,
)
    requires
        has(network, n),
        network.routers[n].links.contains(l),
        cut_off(network, wiring, d, n),
    ensures
        cut_off(network, wiring, d, other(wiring, n, l)),
{
    assert forall|links: nat| !connected(network, wiring, d, other(wiring, n, l), links) by {
        if connected(network, wiring, d, other(wiring, n, l), links) {
            assert(connected(network, wiring, d, n, links + 1));
        }
    }
}

/// The report over a link is the offer from the other end, one round ago.
pub(crate) proof fn heard_from<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    t: int,
    n: N,
    l: L,
)
    requires
        obeys_cmp::<C>(),
        rolls(wiring, policies, d, moments),
        0 < t < moments.len(),
        has(moments[t], n),
        n != d,
        table(moments[t], d, n).reports.contains_key(l),
    ensures
        moments[0].routers[n].links.contains(l),
        has(moments[t - 1], other(wiring, n, l)),
        offer(moments[t - 1], d, other(wiring, n, l)) == Some(
            table(moments[t], d, n).reports[l].distance,
        ),
{
    at_moment(wiring, policies, d, moments, t);
    at_moment(wiring, policies, d, moments, t - 1);
    assert(has(moments[t - 1], n));
    assert(table_passed(wiring, d, moments[t - 1], moments[t], n));
    assert(report(table(moments[t], d, n), l) is Some);
    assert(moments[t - 1].routers[n].links.contains(l));
}

/// The selected route was offered by its neighbour one round ago, and was better there.
pub(crate) proof fn offered_before<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    t: int,
    n: N,
) -> (l: L)
    requires
        obeys_cmp::<C>(),
        rolls(wiring, policies, d, moments),
        0 < t < moments.len(),
        has(moments[t], n),
        n != d,
        offer(moments[t], d, n) is Some,
    ensures
        table(moments[t], d, n).selected.unwrap().link == l,
        moments[0].routers[n].links.contains(l),
        has(moments[t - 1], other(wiring, n, l)),
        offer(moments[t - 1], d, other(wiring, n, l)) == Some(
            reported(table(moments[t], d, n).selected.unwrap()),
        ),
        better(
            reported(table(moments[t], d, n).selected.unwrap()),
            offer(moments[t], d, n).unwrap(),
        ),
        beats(reported(table(moments[t], d, n).selected.unwrap()), promised(moments[t], d, n)),
{
    at_moment(wiring, policies, d, moments, t);
    assert(is_consistent(moments[t].routers[n].table(d)));
    let l = table(moments[t], d, n).selected.unwrap().link;
    heard_from(wiring, policies, d, moments, t, n, l);
    l
}

pub(crate) proof fn nothing_is_left<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    k: int,
    now: Network<N, L, C>,
    n: N,
)
    requires
        obeys_cmp::<C>(),
        rolls(wiring, policies, d, moments),
        moments[0].routers.len() <= k < moments.len(),
        in_round(wiring, policies, d, moments[k], now),
        has(moments[0], n),
        cut_off(moments[0], wiring, d, n),
    ensures
        now.routers[n].table(d).hops.len() == 0,
{
    let start = moments[0];
    let bad = |t: int, m: N|
        has(moments[t], m) && m != d && offer(moments[t], d, m) is Some && cut_off(
            start,
            wiring,
            d,
            m,
        );
    assert(connected(start, wiring, d, d, 0));
    assert(goes_on(d, moments, 0, bad)) by {
        assert forall|t: int, m: N| 0 < t < moments.len() && #[trigger] bad(t, m) implies exists|
            from: N,
        | #[trigger]
            bad(t - 1, from) && {
                let was = offer(moments[t - 1], d, from).unwrap();
                &&& better(was, offer(moments[t], d, m).unwrap())
                &&& beats(was, promised(moments[t], d, m))
            } by {
            at_moment(wiring, policies, d, moments, t);
            let l = offered_before(wiring, policies, d, moments, t, m);
            assert(has(start, m));
            cut_off_together(start, wiring, d, m, l);
            assert(bad(t - 1, other(wiring, m, l)));
        }
    }
    at_moment(wiring, policies, d, moments, k);
    nothing_moves(wiring, policies, d, moments[k], now);
    assert(has(moments[k], n) && has(now, n));
    let t = now.routers[n].table(d);
    if t.hops.len() > 0 {
        assert(is_consistent(t));
        assert(t.hops.contains(t.hops[0]));
        let l = t.hops[0].link;
        let m = other(wiring, n, l);
        assert(start.routers.dom().contains(n));
        assert(k > 0);
        at_each_moment(wiring, policies, |l: L, c: C| None, d, moments[k], now, n);
        assert(t.reports.contains_key(l) && report(t, l) is Some);
        assert(start.routers[n].links.contains(l));
        cut_off_together(start, wiring, d, n, l);
        assert(has(moments[k], m));
        if report(t, l) == report(table(moments[k], d, n), l) {
            heard_from(wiring, policies, d, moments, k, n, l);
            assert(bad(k - 1, m));
            it_is_over(wiring, policies, d, moments, 0, bad, k - 1, m);
        } else {
            assert(bad(k, m));
            it_is_over(wiring, policies, d, moments, 0, bad, k, m);
        }
    }
}

/// What was never there does not turn up.
pub(crate) proof fn nobody_knows_it<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    k: int,
)
    requires
        obeys_cmp::<C>(),
        0 <= k < moments.len(),
        sound(moments[0], wiring),
        forall|k: int|
            0 <= k < moments.len() - 1 ==> round(
                wiring,
                policies,
                d,
                #[trigger] moments[k],
                moments[k + 1],
            ),
        !moments[0].routers.contains_key(d),
    ensures
        sound(moments[k], wiring),
        moments[k].routers.dom() == moments[0].routers.dom(),
    decreases k,
{
    if k > 0 {
        nobody_knows_it(wiring, policies, d, moments, k - 1);
        assert(round(wiring, policies, d, moments[k - 1], moments[k - 1 + 1]));
        let p = parts(wiring, policies, d, moments[k - 1], moments[k]);
    }
}

// Recovery.

/// The conditions of recovery, without the history.
pub(crate) open spec fn recovers<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    extends: Extends<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
) -> bool {
    &&& rolls(wiring, policies, d, moments)
    &&& forall|n: N| #[trigger] has(moments[0], n) ==> steady(policies(n), extend_at(extends, n))
    &&& numbered(moments[0], d)
    &&& number(moments[0], d) + moments.len() <= u64::MAX
    &&& limits_suffice(moments[0])
}

proof fn settled_at<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    extends: Extends<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    t: int,
    n: N,
)
    requires
        obeys_cmp::<C>(),
        recovers(wiring, policies, extends, d, moments),
        0 < t < moments.len(),
        has(moments[0], n),
        n != d,
    ensures
        settled(extend_at(extends, n), table(moments[t], d, n)),
{
    at_moment(wiring, policies, d, moments, t - 1);
    assert(has(moments[t - 1], n));
    assert(round(wiring, policies, d, moments[t - 1], moments[t - 1 + 1]));
    let extend = extend_at(extends, n);
    a_steady_round(wiring, policies, extend, d, moments[t - 1], moments[t], n);
}

/// After as many rounds as there are routers, no offer gets worse any more.
proof fn an_offer_lasts<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    extends: Extends<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    t: int,
    n: N,
)
    requires
        obeys_cmp::<C>(),
        recovers(wiring, policies, extends, d, moments),
        moments[0].routers.len() <= t + 1,
        0 <= t,
        t + 1 < moments.len(),
        has(moments[0], n),
        n != d,
    ensures
        offer(moments[t], d, n) matches Some(once) ==> still(offer(moments[t + 1], d, n), once),
{
    let bad = |t: int, m: N|
        0 <= t && t + 1 < moments.len() && has(moments[t], m) && m != d && (offer(
            moments[t],
            d,
            m,
        ) matches Some(once) && !still(offer(moments[t + 1], d, m), once));
    assert(goes_on(d, moments, 0, bad)) by {
        assert forall|t: int, m: N| 0 < t < moments.len() && #[trigger] bad(t, m) implies exists|
            from: N,
        | #[trigger]
            bad(t - 1, from) && {
                let was = offer(moments[t - 1], d, from).unwrap();
                &&& better(was, offer(moments[t], d, m).unwrap())
                &&& beats(was, promised(moments[t], d, m))
            } by {
            let extend = extend_at(extends, m);
            let once = offer(moments[t], d, m).unwrap();
            at_moment(wiring, policies, d, moments, t);
            at_moment(wiring, policies, d, moments, t - 1);
            assert(has(moments[0], m));
            settled_at(wiring, policies, extends, d, moments, t, m);
            assert(round(wiring, policies, d, moments[t], moments[t + 1]));
            a_steady_round(wiring, policies, extend, d, moments[t], moments[t + 1], m);
            let news = news(wiring, moments[t], d, m);
            let l = choose|l: L| #[trigger]
                let_down(extend, table(moments[t], d, m), news, once, l);
            heard_from(wiring, policies, d, moments, t, m, l);
            total_order::<C>();
            let from = other(wiring, m, l);
            assert(has(moments[t], from));
            assert(from != d);
            assert(bad(t - 1, from));
        }
    }
    at_moment(wiring, policies, d, moments, t);
    it_is_over(wiring, policies, d, moments, 0, bad, t, n);
    assert(has(moments[t], n));
}

/// So no report that a route stands on gets worse.
proof fn nobody_is_let_down<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    extends: Extends<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    t: int,
    n: N,
    once: Distance<C>,
    l: L,
)
    requires
        obeys_cmp::<C>(),
        recovers(wiring, policies, extends, d, moments),
        moments[0].routers.len() <= t < moments.len(),
        has(moments[0], n),
        n != d,
    ensures
        !let_down(
            extend_at(extends, n),
            table(moments[t], d, n),
            news(wiring, moments[t], d, n),
            once,
            l,
        ),
{
    let m = other(wiring, n, l);
    at_moment(wiring, policies, d, moments, t);
    at_moment(wiring, policies, d, moments, t - 1);
    assert(has(moments[t], n));
    if report(table(moments[t], d, n), l) is Some {
        heard_from(wiring, policies, d, moments, t, n, l);
        assert(has(moments[0], m));
        if m == d {
            total_order::<C>();
        } else {
            an_offer_lasts(wiring, policies, extends, d, moments, t - 1, m);
        }
    }
}

proof fn a_route_stays<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    extends: Extends<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    t: int,
    later: int,
    n: N,
)
    requires
        obeys_cmp::<C>(),
        recovers(wiring, policies, extends, d, moments),
        moments[0].routers.len() <= t + 1,
        0 <= t <= later < moments.len(),
        has(moments[0], n),
        offer(moments[t], d, n) is Some,
    ensures
        offer(moments[later], d, n) is Some,
    decreases later,
{
    if t < later && n != d {
        a_route_stays(wiring, policies, extends, d, moments, t, later - 1, n);
        an_offer_lasts(wiring, policies, extends, d, moments, later - 1, n);
    }
}

proof fn one_more_link<N, L, C>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    extends: Extends<N, L, C>,
    d: N,
    n: N,
    l: L,
    links: nat,
    before: C,
    cost: C,
)
    requires
        has(network, n),
        network.routers[n].links.contains(l),
        adds_up(network, wiring, extends, d, other(wiring, n, l), links, before),
        extends(End { node: n, link: l }, before) == Some(cost),
    ensures
        adds_up(network, wiring, extends, d, n, links + 1, cost),
{
    assert((links + 1 - 1) as nat == links);
}

/// An offer comes from the destination itself. Its number is not older than the first moment that
/// is as many rounds ago as there are other routers, and its cost is the sum of a way.
pub(crate) proof fn an_offer_is_true<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    extends: Extends<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    start: int,
    t: int,
    n: N,
)
    requires
        obeys_cmp::<C>(),
        recovers(wiring, policies, extends, d, moments),
        0 <= start,
        start + moments[0].routers.len() <= t + 1,
        t < moments.len(),
        has(moments[0], n),
    ensures
        offer(moments[t], d, n) matches Some(distance) ==> {
            &&& distance.sequence >= number(moments[start], d)
            &&& adds_up(moments[0], wiring, extends, d, n, (t - start) as nat, distance.cost)
        },
{
    let is_true = |t: int, m: N|
        {
            let distance = offer(moments[t], d, m).unwrap();
            &&& distance.sequence >= number(moments[start], d)
            &&& adds_up(moments[0], wiring, extends, d, m, (t - start) as nat, distance.cost)
        };
    let bad = |t: int, m: N|
        start <= t && has(moments[t], m) && m != d && offer(moments[t], d, m) is Some && !is_true(
            t,
            m,
        );
    assert forall|t: int| start <= t < moments.len() implies #[trigger] is_true(t, d) by {
        at_moment(wiring, policies, d, moments, t);
        number_grows(wiring, policies, d, moments, start, t);
        assert(same_frame(moments[0].routers[d], moments[t].routers[d]));
    }
    assert(goes_on(d, moments, start, bad)) by {
        assert forall|t: int, m: N| start < t < moments.len() && #[trigger] bad(
            t,
            m,
        ) implies exists|from: N| #[trigger]
            bad(t - 1, from) && {
                let was = offer(moments[t - 1], d, from).unwrap();
                &&& better(was, offer(moments[t], d, m).unwrap())
                &&& beats(was, promised(moments[t], d, m))
            } by {
            at_moment(wiring, policies, d, moments, t);
            assert(has(moments[0], m));
            settled_at(wiring, policies, extends, d, moments, t, m);
            let l = offered_before(wiring, policies, d, moments, t, m);
            let from = other(wiring, m, l);
            let route = table(moments[t], d, m).selected.unwrap();
            assert(extends(End { node: m, link: l }, route.reported) == Some(route.cost));
            if is_true(t - 1, from) {
                let links = (t - 1 - start) as nat;
                let network = moments[0];
                one_more_link(
                    network,
                    wiring,
                    extends,
                    d,
                    m,
                    l,
                    links,
                    route.reported,
                    route.cost,
                );
                assert(is_true(t, m));
            }
            assert(bad(t - 1, from));
        }
    }
    at_moment(wiring, policies, d, moments, t);
    assert(has(moments[t], n));
    if n == d {
        assert(is_true(t, d));
    } else {
        it_is_over(wiring, policies, d, moments, start, bad, t, n);
        assert(offer(moments[t], d, n) is Some ==> is_true(t, n));
    }
}

/// Without an offer the promise stays as it is.
proof fn a_promise_waits<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    t: int,
    later: int,
    n: N,
)
    requires
        obeys_cmp::<C>(),
        rolls(wiring, policies, d, moments),
        0 <= t <= later < moments.len(),
        has(moments[0], n),
        n != d,
        forall|k: int| t <= k < later ==> offer(#[trigger] moments[k], d, n) is None,
    ensures
        promised(moments[later], d, n) == promised(moments[t], d, n),
    decreases later,
{
    if t < later {
        a_promise_waits(wiring, policies, d, moments, t, later - 1, n);
        at_moment(wiring, policies, d, moments, later - 1);
        at_moment(wiring, policies, d, moments, later);
        assert(has(moments[later - 1], n));
        assert(offer(moments[later - 1], d, n) is None);
        assert(table_passed(wiring, d, moments[later - 1], moments[later], n));
    }
}

/// With a usable report that beats the promise there is a route. With any other the link is blocked.
proof fn a_good_report_is_used<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    extends: Extends<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    t: int,
    n: N,
    l: L,
)
    requires
        obeys_cmp::<C>(),
        recovers(wiring, policies, extends, d, moments),
        moments[0].routers.len() < t < moments.len(),
        has(moments[0], n),
        n != d,
        usable(moments[0], wiring, extends, d, End { node: n, link: l }),
        offer(moments[t - 1], d, other(wiring, n, l)) is Some,
    ensures
        report(table(moments[t], d, n), l) == offer(moments[t - 1], d, other(wiring, n, l)),
        beats(
            offer(moments[t - 1], d, other(wiring, n, l)).unwrap(),
            promised(moments[t], d, n),
        ) ==> offer(moments[t], d, n) is Some,
        offer(moments[t], d, n) is Some || exists|i: int|
            0 <= i < table(moments[t], d, n).blocked.len() && (#[trigger] table(
                moments[t],
                d,
                n,
            ).blocked[i]).link == l,
{
    let m = other(wiring, n, l);
    let from = offer(moments[t - 1], d, m).unwrap();
    let all = moments[0].routers.len();
    at_moment(wiring, policies, d, moments, t - 1);
    at_moment(wiring, policies, d, moments, t);
    assert(has(moments[t - 1], n));
    assert(limits_suffice(moments[t - 1]));
    assert(table_passed(wiring, d, moments[t - 1], moments[t], n));
    assert(moments[0].routers.contains_key(n) && moments[0].routers[n].links.contains(l));
    assert(has(moments[0], m));
    let table = table(moments[t], d, n);
    assert(report(table, l) == news(wiring, moments[t - 1], d, n)(l));
    an_offer_is_true(wiring, policies, extends, d, moments, t - 1 - all, t - 1, m);
    let sum = extends(End { node: n, link: l }, from.cost).unwrap();
    settled_at(wiring, policies, extends, d, moments, t, n);
    let answers = answers_of(extend_at(extends, n), table.reports);
    let route = Route { link: l, sequence: from.sequence, reported: from.cost, cost: sum };
    assert(answers[l] == Some(sum));
    if beats(from, promised(moments[t], d, n)) {
        assert(table.selectable(answers, route));
    } else if table.offer() is None {
        assert(table.is_blocked(answers, route));
        assert(table.blocked.contains(route));
        assert(table.blocked[table.blocked.index_of(route)].link == l);
    }
}

proof fn all_flows<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    extends: Extends<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    t: int,
)
    requires
        obeys_cmp::<C>(),
        recovers(wiring, policies, extends, d, moments),
        moments[0].routers.len() <= t < moments.len(),
    ensures
        flows(moments[t], wiring, d),
{
    at_moment(wiring, policies, d, moments, t);
    at_moment(wiring, policies, d, moments, t - 1);
    assert forall|n: N| #[trigger] has(moments[t], n) && n != d implies (table(
        moments[t],
        d,
        n,
    ).selected matches Some(route) ==> {
        let m = other(wiring, n, route.link);
        m == d || table(moments[t], d, m).selected is Some
    }) by {
        if table(moments[t], d, n).selected is Some {
            let l = offered_before(wiring, policies, d, moments, t, n);
            assert(has(moments[0], other(wiring, n, l)));
            a_route_stays(
                wiring,
                policies,
                extends,
                d,
                moments,
                t - 1,
                t,
                other(wiring, n, l),
            );
        }
    }
}

/// A router whose neighbour has a route, but that has none itself, gets the number raised.
proof fn it_asks<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    extends: Extends<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    k: int,
    n: N,
    l: L,
)
    requires
        obeys_cmp::<C>(),
        recovers(wiring, policies, extends, d, moments),
        moments[0].routers.len() < k,
        k + 1 < moments.len(),
        has(moments[0], n),
        n != d,
        usable(moments[0], wiring, extends, d, End { node: n, link: l }),
        offer(moments[k - 1], d, other(wiring, n, l)) is Some,
        offer(moments[k], d, n) is None,
        offer(moments[k + 1], d, n) is None,
    ensures
        promised(moments[k], d, n) matches Some(promise) && number(moments[k + 1], d)
            > promise.sequence,
{
    hide(sound);
    hide(round);
    let m = other(wiring, n, l);
    a_good_report_is_used(wiring, policies, extends, d, moments, k, n, l);
    at_moment(wiring, policies, d, moments, k);
    at_moment(wiring, policies, d, moments, k + 1);
    assert(has(moments[k], n) && has(moments[0], m));
    let promise = promised(moments[k], d, n).unwrap();
    let sequence = (promise.sequence + 1) as u64;
    assert(table(moments[k], d, n).needs(l, sequence));
    all_flows(wiring, policies, extends, d, moments, k + 1);
    a_route_stays(wiring, policies, extends, d, moments, k - 1, k + 1, m);
    assert(round(wiring, policies, d, moments[k], moments[k + 1]));
    a_request_helps(wiring, policies, d, moments[k], moments[k + 1], n, l, sequence);
}

/// If the other end of a usable link has a route, this end has one soon.
proof fn the_next_one_follows<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    extends: Extends<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    t: int,
    n: N,
    l: L,
)
    requires
        obeys_cmp::<C>(),
        recovers(wiring, policies, extends, d, moments),
        moments[0].routers.len() <= t,
        t + moments[0].routers.len() + 2 < moments.len(),
        has(moments[0], n),
        usable(moments[0], wiring, extends, d, End { node: n, link: l }),
        offer(moments[t], d, other(wiring, n, l)) is Some,
    ensures
        offer(moments[t + moments[0].routers.len() + 2], d, n) is Some,
{
    let end = t + moments[0].routers.len() + 2;
    let m = other(wiring, n, l);
    if n != d && offer(moments[end], d, n) is None {
        at_moment(wiring, policies, d, moments, t);
        assert(moments[0].routers.contains_key(n) && moments[0].routers[n].links.contains(l));
        assert(has(moments[0], m));
        assert forall|k: int| t <= k < end implies offer(#[trigger] moments[k], d, n) is None by {
            if offer(moments[k], d, n) is Some {
                a_route_stays(wiring, policies, extends, d, moments, k, end, n);
            }
        }
        let k = t + 1;
        it_asks(wiring, policies, extends, d, moments, k, n, l);
        // The number comes to the neighbour.
        a_route_stays(wiring, policies, extends, d, moments, t, end - 1, m);
        an_offer_is_true(wiring, policies, extends, d, moments, k + 1, end - 1, m);
        a_promise_waits(wiring, policies, d, moments, k, end, n);
        a_good_report_is_used(wiring, policies, extends, d, moments, end, n, l);
    }
}

/// Everybody with a path has a route.
pub(crate) open spec fn all_served<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    extends: Extends<N, L, C>,
    d: N,
    start: Network<N, L, C>,
    now: Network<N, L, C>,
) -> bool {
    forall|n: N, links: nat| #[trigger]
        has_path(start, wiring, extends, d, n, links) ==> offer(now, d, n) is Some
}

/// On a path to the destination, the last router without a route.
proof fn last_without<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    extends: Extends<N, L, C>,
    d: N,
    start: Network<N, L, C>,
    now: Network<N, L, C>,
    n: N,
    links: nat,
) -> (r: (N, L))
    requires
        has_path(start, wiring, extends, d, n, links),
        offer(now, d, n) is None,
    ensures
        has(start, r.0),
        offer(now, d, r.0) is None,
        usable(start, wiring, extends, d, End { node: r.0, link: r.1 }),
        offer(now, d, other(wiring, r.0, r.1)) is Some,
    decreases links,
{
    let l = choose|l: L| #[trigger]
        usable(start, wiring, extends, d, End { node: n, link: l }) && has_path(
            start,
            wiring,
            extends,
            d,
            wiring(End { node: n, link: l }).node,
            (links - 1) as nat,
        );
    let m = other(wiring, n, l);
    if offer(now, d, m) is Some {
        (n, l)
    } else {
        last_without(wiring, extends, d, start, now, m, (links - 1) as nat)
    }
}

/// After each such stretch of rounds, one more has a route, or all have one that can.
proof fn one_after_the_other<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    extends: Extends<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    stretches: nat,
) -> (served: Set<N>)
    requires
        obeys_cmp::<C>(),
        recovers(wiring, policies, extends, d, moments),
        moments[0].routers.len() + stretches * (moments[0].routers.len() + 2) < moments.len(),
    ensures
        ({
            let all = moments[0].routers.len() as int;
            let now = moments[all + stretches * (all + 2)];
            all_served(wiring, extends, d, moments[0], now) || {
                &&& served.len() == stretches + 1
                &&& served.subset_of(moments[0].routers.dom())
                &&& forall|n: N| #[trigger] served.contains(n) ==> offer(now, d, n) is Some
            }
        }),
    decreases stretches,
{
    let all = moments[0].routers.len() as int;
    if stretches == 0 {
        Set::empty().insert(d)
    } else {
        let before = (stretches - 1) as nat;
        assert(all + stretches * (all + 2) == all + before * (all + 2) + (all + 2))
            by (nonlinear_arith)
            requires
                stretches == before + 1,
        ;
        assert(before * (all + 2) >= 0) by (nonlinear_arith)
            requires
                all >= 0,
        ;
        let served = one_after_the_other(wiring, policies, extends, d, moments, before);
        let t = all + before * (all + 2);
        let end = t + all + 2;
        let start = moments[0];
        if all_served(wiring, extends, d, start, moments[t]) {
            assert forall|n: N, links: nat| #[trigger]
                has_path(start, wiring, extends, d, n, links) implies offer(
                moments[end],
                d,
                n,
            ) is Some by {
                a_route_stays(wiring, policies, extends, d, moments, t, end, n);
            }
            served
        } else {
            let (n, links) = choose|n: N, links: nat| #[trigger]
                has_path(start, wiring, extends, d, n, links) && offer(moments[t], d, n) is None;
            let (x, l) = last_without(wiring, extends, d, start, moments[t], n, links);
            the_next_one_follows(wiring, policies, extends, d, moments, t, x, l);
            let more = served.insert(x);
            assert forall|n: N| #[trigger] more.contains(n) implies offer(
                moments[end],
                d,
                n,
            ) is Some by {
                if n != x {
                    a_route_stays(wiring, policies, extends, d, moments, t, end, n);
                }
            }
            more
        }
    }
}

proof fn all_are_served<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    extends: Extends<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    k: int,
)
    requires
        obeys_cmp::<C>(),
        recovers(wiring, policies, extends, d, moments),
        moments[0].routers.len() * (moments[0].routers.len() + 2) <= k < moments.len(),
    ensures
        all_served(wiring, extends, d, moments[0], moments[k]),
{
    let start = moments[0];
    let all = start.routers.len() as int;
    assert(start.routers.dom().contains(d));
    assert(all > 0);
    let stretches = (all - 1) as nat;
    let t = all + stretches * (all + 2);
    assert(all <= t <= all * (all + 2)) by (nonlinear_arith)
        requires
            t == all + stretches * (all + 2),
            stretches == all - 1,
            all > 0,
    ;
    let served = one_after_the_other(wiring, policies, extends, d, moments, stretches);
    if !all_served(wiring, extends, d, start, moments[t]) {
        vstd::set_lib::lemma_subset_equality(served, start.routers.dom());
    }
    assert forall|n: N, links: nat| #[trigger]
        has_path(start, wiring, extends, d, n, links) implies offer(moments[k], d, n) is Some by {
        assert(start.routers.dom().contains(n));
        assert(offer(moments[t], d, n) is Some);
        a_route_stays(wiring, policies, extends, d, moments, t, k, n);
    }
}

/// Every hop of a router with a route leads to one that has a route as well.
pub(crate) open spec fn closed_under_hops<N, L, C: Ord>(
    network: Network<N, L, C>,
    wiring: Wiring<N, L>,
    d: N,
) -> bool {
    forall|n: N, l: L|
        has(network, n) && n != d && offer(network, d, n) is Some && #[trigger] report(
            table(network, d, n),
            l,
        ) is Some ==> offer(network, d, #[trigger] other(wiring, n, l)) is Some
}

/// From a router with a route, every way along hops gets to the destination.
proof fn every_way_arrives<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    d: N,
    network: Network<N, L, C>,
    visited: Set<N>,
    n: N,
    links: nat,
)
    requires
        obeys_cmp::<C>(),
        sound(network, wiring),
        joined(network, wiring),
        has(network, d),
        closed_under_hops(network, wiring, d),
        has(network, n),
        offer(network, d, n) is Some,
        visited.subset_of(network.routers.dom().remove(d)),
        visited.len() + links + 1 >= network.routers.len(),
        forall|v: N| #[trigger]
            visited.contains(v) && n != d ==> (promised(network, d, n) matches Some(new) && beats(
                new,
                promised(network, d, v),
            )),
    ensures
        arrives(network, wiring, d, n, links),
    decreases links,
{
    if n != d {
        distance_order::<C>();
        let t = network.routers[n].table(d);
        let route = t.selected.unwrap();
        let there = network.routers.dom().remove(d);
        let more = visited.insert(n);
        assert(is_consistent(t));
        assert(t.hops.contains(route));
        assert(t.hops[t.hops.index_of(route)].link == route.link);
        assert(t.reports.contains_key(route.link));
        assert(network.routers[n].links.contains(route.link));
        assert(transfer(network, wiring, d, End { node: n, link: route.link }));
        assert(!visited.contains(n));
        assert(more.subset_of(there));
        vstd::set_lib::lemma_len_subset(more, there);
        assert(there.len() + 1 == network.routers.len());
        assert forall|l: L| #[trigger]
            transfer(network, wiring, d, End { node: n, link: l }) implies arrives(
            network,
            wiring,
            d,
            wiring(End { node: n, link: l }).node,
            (links - 1) as nat,
        ) by {
            let m = other(wiring, n, l);
            hop_improves(network, wiring, d, End { node: n, link: l });
            let j = choose|j: int| 0 <= j < t.hops.len() && (#[trigger] t.hops[j]).link == l;
            assert(t.hops.contains(t.hops[j]));
            assert(report(t, l) is Some);
            every_way_arrives(wiring, d, network, more, m, (links - 1) as nat);
        }
    }
}

pub(crate) proof fn they_recover<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    extends: Extends<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    k: int,
    now: Network<N, L, C>,
    n: N,
    links: nat,
)
    requires
        obeys_cmp::<C>(),
        recovers(wiring, policies, extends, d, moments),
        moments[0].routers.len() * (moments[0].routers.len() + 2) <= k < moments.len(),
        in_round(wiring, policies, d, moments[k], now),
        has_path(moments[0], wiring, extends, d, n, links),
    ensures
        arrives(now, wiring, d, n, (moments[0].routers.len() - 1) as nat),
{
    let all = moments[0].routers.len() as int;
    assert(all <= all * (all + 2)) by (nonlinear_arith);
    at_moment(wiring, policies, d, moments, k);
    all_are_served(wiring, policies, extends, d, moments, k);
    assert(moments[0].routers.dom().contains(n));
    nothing_moves(wiring, policies, d, moments[k], now);
    assert forall|m: N| #[trigger] has(moments[0], m) && offer(moments[k], d, m) is Some implies offer(
        now,
        d,
        m,
    ) is Some by {
        if m != d {
            routes_stay_in_round(wiring, policies, extends, d, moments, k, now, m);
        }
    }
    assert(closed_under_hops(now, wiring, d)) by {
        assert forall|m: N, l: L|
            has(now, m) && m != d && offer(now, d, m) is Some && #[trigger] report(
                table(now, d, m),
                l,
            ) is Some implies offer(now, d, #[trigger] other(wiring, m, l)) is Some by {
            let from = other(wiring, m, l);
            assert(has(moments[k], m));
            assert(now.routers[m].table(d).reports.contains_key(l));
            assert(has(now, from));
            assert(has(moments[0], from));
            at_each_moment(wiring, policies, extend_at(extends, m), d, moments[k], now, m);
            if report(table(now, d, m), l) == report(table(moments[k], d, m), l) {
                heard_from(wiring, policies, d, moments, k, m, l);
                a_route_stays(wiring, policies, extends, d, moments, k - 1, k, from);
            }
        }
    }
    assert(has(moments[0], n));
    every_way_arrives(wiring, d, now, Set::empty(), n, (all - 1) as nat);
}

/// Nor does a route go within a round.
proof fn routes_stay_in_round<N, L, C: Ord>(
    wiring: Wiring<N, L>,
    policies: Policies<N, L, C>,
    extends: Extends<N, L, C>,
    d: N,
    moments: Seq<Network<N, L, C>>,
    k: int,
    now: Network<N, L, C>,
    n: N,
)
    requires
        obeys_cmp::<C>(),
        recovers(wiring, policies, extends, d, moments),
        moments[0].routers.len() <= k < moments.len(),
        in_round(wiring, policies, d, moments[k], now),
        has(moments[0], n),
        n != d,
        offer(moments[k], d, n) is Some,
    ensures
        offer(now, d, n) is Some,
{
    let extend = extend_at(extends, n);
    let once = offer(moments[k], d, n).unwrap();
    assert(moments[0].routers.dom().contains(n));
    at_moment(wiring, policies, d, moments, k);
    settled_at(wiring, policies, extends, d, moments, k, n);
    assert(has(moments[k], n));
    at_each_moment(wiring, policies, extend, d, moments[k], now, n);
    assert forall|l: L| !#[trigger] let_down(
        extend,
        table(moments[k], d, n),
        news(wiring, moments[k], d, n),
        once,
        l,
    ) by {
        nobody_is_let_down(wiring, policies, extends, d, moments, k, n, once, l);
    }
}

} // verus!
