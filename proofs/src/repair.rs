//! An example for recovery. D is 3, A is 1 and B is 2. A reaches D over a link of its own at a cost
//! of 2, and tells everybody. Then this link is lost. The other way, over B, costs 4. A's promise
//! forbids it, so A has no route until its requests have raised the number of D.
use crate::examples::*;
use crate::network::*;
use crate::possible::*;
use crate::recovery::*;
use crate::rounds::{history_is_sound, number, numbered, offer, promised, table, table_passed};
use crate::settling::{an_offer_is_true, at_moment, heard_from, recovers};
use root::model::*;
use root::{Distance, Update};
use vstd::laws_cmp::*;
use vstd::prelude::*;

verus! {

/// A - D costs 2, B - D costs 3, and A - B costs 1.
spec fn weight(link: int) -> int {
    if link == 13 || link == 31 {
        2
    } else if link == 23 || link == 32 {
        3
    } else {
        1
    }
}

spec fn extends() -> Extends<int, int, u64> {
    |end: End<int, int>, cost: u64|
        if cost + weight(end.link) <= u64::MAX {
            Some((cost + weight(end.link)) as u64)
        } else {
            None
        }
}

spec fn policies() -> Policies<int, int, u64> {
    |n: int| any_steady(extend_at(extends(), n))
}

spec fn remove(node: int, link: int) -> Action<int, int, u64> {
    Action::Turn { node, event: Event::RemoveLink { link } }
}

/// What A knows after its link is gone: only its promise.
spec fn a_promise() -> Table<int, u64> {
    Table {
        reports: Map::empty(),
        best_advertised: Some(first(2)),
        selected: None,
        hops: Seq::empty(),
        blocked: Seq::empty(),
    }
}

spec fn a_link_is_lost() -> Seq<Net> {
    let n0 = empty_network();
    let n1 = after(n0, start(3, 0), no_tables());
    let n2 = after(n1, start(2, 0), no_tables());
    let n3 = after(n2, start(1, 0), no_tables());
    let n4 = after(n3, add_link(3, 31), no_tables());
    let n5 = after(n4, add_link(3, 32), no_tables());
    let n6 = after(n5, add_link(2, 23), no_tables());
    let n7 = after(n6, add_link(2, 21), no_tables());
    let n8 = after(n7, add_link(1, 12), no_tables());
    let n9 = after(n8, add_link(1, 13), no_tables());
    let n10 = after(n9, advertise(3), no_tables());
    let n11 = after(n10, receive(1, 13, first(0)), map![3int => one_route(13, first(0), 2, None)]);
    let n12 = after(n11, advertise(1), map![3int => one_route(13, first(0), 2, Some(first(2)))]);
    let n13 = after(n12, remove(1, 13), map![3int => a_promise()]);
    let n14 = after(n13, remove(3, 31), no_tables());
    seq![n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14]
}

proof fn it_is_a_run()
    ensures
        is_run(wiring(), a_link_is_lost()),
        number_is_kept(a_link_is_lost(), 3),
{
    broadcast use group_laws_cmp;

    let run = a_link_is_lost();
    let w = wiring();
    one_route_is_consistent(13, first(0), 2, None);
    one_route_is_consistent(13, first(0), 2, Some(first(2)));
    assert(a_promise().consistent(Map::empty()));
    assert(acts(run[0], w, start(3, 0), run[1]));
    assert(acts(run[1], w, start(2, 0), run[2]));
    assert(acts(run[2], w, start(1, 0), run[3]));
    assert(acts(run[3], w, add_link(3, 31), run[4]));
    assert(acts(run[4], w, add_link(3, 32), run[5]));
    assert(acts(run[5], w, add_link(2, 23), run[6]));
    assert(acts(run[6], w, add_link(2, 21), run[7]));
    assert(acts(run[7], w, add_link(1, 12), run[8]));
    assert(acts(run[8], w, add_link(1, 13), run[9]));
    assert(acts(run[9], w, advertise(3), run[10]));
    learns(run[10], 1, 13, first(0), 2);
    assert(acts(run[10], w, receive(1, 13, first(0)), run[11]));
    assert(acts(run[11], w, advertise(1), run[12]));
    assert(run[12].routers[1].table(3).reports.remove(13) =~= Map::empty());
    assert(run[12].routers[1].table(3).reports.contains_key(13));
    assert(acts(run[12], w, remove(1, 13), run[13]));
    assert(acts(run[13], w, remove(3, 31), run[14]));
    assert forall|i: int| 0 <= i < run.len() - 1 implies next(#[trigger] run[i], w, run[i + 1]) && (
    run[i].routers.contains_key(3) ==> run[i + 1].routers[3].sequence >= run[i].routers[3].sequence) by {
        if i < 5 {
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
        } else if i < 10 {
            assert(i == 5 || i == 6 || i == 7 || i == 8 || i == 9);
        } else {
            assert(i == 10 || i == 11 || i == 12 || i == 13);
        }
    }
}

/// The network after the loss.
spec fn lost() -> Net {
    a_link_is_lost()[14]
}

proof fn the_policies_are_steady()
    ensures
        all_can_choose(policies()),
        forall|n: int| #[trigger] steady(policies()(n), extend_at(extends(), n)),
{
    broadcast use group_laws_cmp;

    assert forall|n: int| #[trigger] always_chooses(policies()(n)) && forall|
        d: int,
        old: Table<int, u64>,
        new: Table<int, u64>,
    | #[trigger] policies()(n)(d, old, new) ==> is_consistent(new) by {
        assert forall|d: int, before: Table<int, u64>, now: Table<int, u64>| #[trigger]
            can_choose(policies()(n), d, before, now) by {
            steady_can_choose::<int, int, u64>(extend_at(extends(), n), d, before, now);
        }
    }
}

/// The sums stay small, and away from D they are at least what the way over B costs.
proof fn sums(node: int, links: nat, cost: u64)
    requires
        adds_up(lost(), wiring(), extends(), 3, node, links, cost),
    ensures
        cost <= 3 * links,
        node == 3 || node == 2 && cost >= 3 || node == 1 && cost >= 4,
    decreases links,
{
    if !(node == 3 && cost == 0) {
        let (l, before) = choose|l: int, before: u64|
            lost().routers[node].links.contains(l) && adds_up(
                lost(),
                wiring(),
                extends(),
                3,
                wiring()(End { node, link: l }).node,
                (links - 1) as nat,
                before,
            ) && #[trigger] extends()(End { node, link: l }, before) == Some(cost);
        let next = wiring()(End { node, link: l }).node;
        sums(next, (links - 1) as nat, before);
    }
}

proof fn a_path_is_left()
    ensures
        joined(lost(), wiring()),
        lost().routers.len() == 3,
        limits_suffice(lost()),
        has_path(lost(), wiring(), extends(), 3, 1, 2),
{
    let net = lost();
    assert(net.routers.dom() =~= set![1int, 2int, 3int]);
    assert forall|n: int, l: int| #[trigger] net.routers.contains_key(n)
        && #[trigger] net.routers[n].links.contains(l) implies {
        let end = End { node: n, link: l };
        admitted(net, wiring()(end)) && wiring()(wiring()(end)) == end
    } by {
        assert(n == 1 && l == 12 || n == 2 && (l == 21 || l == 23) || n == 3 && l == 32);
    }
    let (a, b) = (End { node: 1int, link: 12int }, End { node: 2int, link: 23int });
    assert forall|cost: u64| #[trigger]
        adds_up(net, wiring(), extends(), 3, 2, 3, cost) implies extends()(a, cost) matches Some(
        sum,
    ) && less(cost, sum) by {
        sums(2, 3, cost);
    }
    assert forall|cost: u64| #[trigger]
        adds_up(net, wiring(), extends(), 3, 3, 3, cost) implies extends()(b, cost) matches Some(
        sum,
    ) && less(cost, sum) by {
        sums(3, 3, cost);
    }
    assert(usable(net, wiring(), extends(), 3, a));
    assert(usable(net, wiring(), extends(), 3, b));
    assert(has_path(net, wiring(), extends(), 3, 3, 0));
    assert(has_path(net, wiring(), extends(), 3, 2, 1));
}

/// A never forgets its promise.
proof fn it_stays_promised(moments: Seq<Net>, k: int)
    requires
        recovers(wiring(), policies(), extends(), 3, moments),
        moments[0] == lost(),
        0 <= k < moments.len(),
    ensures
        crate::order::covers(promised(moments[k], 3, 1), first(2)),
    decreases k,
{
    broadcast use group_laws_cmp;

    if k > 0 {
        it_stays_promised(moments, k - 1);
        at_moment(wiring(), policies(), 3, moments, k);
        at_moment(wiring(), policies(), 3, moments, k - 1);
        assert(moments[k - 1].routers.dom().contains(1)) by {
            assert(lost().routers.contains_key(1));
        }
        assert(crate::rounds::has(moments[k - 1], 1int));
        assert(table_passed(wiring(), 3, moments[k - 1], moments[k], 1));
        crate::order::distance_order::<u64>();
    }
}

/// All conditions of [`recovery`] are met, A reaches D again, and it needed a request for it: the
/// number of D was 0.
proof fn the_route_is_repaired() -> (moments: Seq<Net>)
    ensures
        stands_still(wiring(), policies(), 3, a_link_is_lost(), moments),
        moments.len() == 16,
        lost().routers[1].table(3).hops.len() == 0,
        arrives(moments[15], wiring(), 3, 1, 2),
        lost().routers[3].sequence == 0,
        moments[15].routers[3].sequence >= 1,
{
    broadcast use group_laws_cmp;

    let (w, history) = (wiring(), a_link_is_lost());
    it_is_a_run();
    the_policies_are_steady();
    a_path_is_left();
    let moments = rounds_can_happen(w, policies(), 3, history, 15);
    let now = moments[15];
    recovery(w, policies(), extends(), 3, history, moments, 15, now, 1, 2);

    history_is_sound(w, history, 3, 14);
    assert(recovers(w, policies(), extends(), 3, moments));
    at_moment(w, policies(), 3, moments, 14);
    at_moment(w, policies(), 3, moments, 15);
    let l = choose|l: int| #[trigger] transfer(now, w, 3, End { node: 1, link: l });
    let t = now.routers[1].table(3);
    let i = choose|i: int| 0 <= i < t.hops.len() && (#[trigger] t.hops[i]).link == l;
    assert(now.routers.contains_key(1));
    assert(is_consistent(t));
    assert(t.hops.contains(t.hops[i]));
    heard_from(w, policies(), 3, moments, 15, 1, l);
    assert(l == 12);
    an_offer_is_true(w, policies(), extends(), 3, moments, 0, 14, 2);
    let heard = offer(moments[14], 3, 2).unwrap();
    sums(2, 14, heard.cost);
    it_stays_promised(moments, 15);
    crate::order::distance_order::<u64>();
    assert(better(heard, first(2)));
    assert(heard.sequence <= number(moments[14], 3)) by {
        crate::rounds::offer_is_numbered(moments[14], w, 3, 2);
    }
    moments
}

} // verus!
