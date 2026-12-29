//! What a router keeps for one destination.
use crate::router::Event;
#[cfg(verus_keep_ghost)]
use crate::{lemmas::*, model::*};
use crate::{Distance, OutgoingRequest, Policy, Request, Route, Update};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::pervasive::{cloned, obeys_clone_eq};
use vstd::prelude::*;

verus! {

broadcast use {vstd::seq_lib::lemma_seq_contains_after_push, by_key_push, no_duplicates_push};

/// The last finite update that came over one link.
pub struct Report<C> {
    pub distance: Distance<C>,
    /// The report no longer counts from this time on.
    pub expires_at: u64,
}

pub struct Destination<P: Policy> {
    /// At most one for each link.
    pub reports: Vec<(P::Link, Report<P::Cost>)>,
    pub best_advertised: Option<Distance<P::Cost>>,
    pub selected: Option<Route<P::Link, P::Cost>>,
    pub hops: Vec<Route<P::Link, P::Cost>>,
}

#[cfg(verus_keep_ghost)]
impl<P: Policy> View for Destination<P> {
    type V = Table<P::Link, P::Cost>;

    open spec fn view(&self) -> Table<P::Link, P::Cost> {
        Table {
            reports: by_key(self.reports@),
            best_advertised: self.best_advertised,
            selected: self.selected,
            hops: self.hops@,
        }
    }
}

pub fn copy<T: Clone>(a: &T) -> (r: T)
    requires
        obeys_clone_eq::<T>(),
    ensures
        r == *a,
{
    let r = a.clone();
    assert(cloned(*a, r));
    r
}

fn is_less<C: Ord>(a: &C, b: &C) -> (r: bool)
    requires
        vstd::laws_cmp::obeys_cmp::<C>(),
    ensures
        r == less(*a, *b),
{
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        reveal(vstd::laws_cmp::obeys_cmp_ord);
    }
    a < b
}

fn does_beat<C: Ord>(sequence: u64, cost: &C, than: &Option<Distance<C>>) -> (r: bool)
    requires
        vstd::laws_cmp::obeys_cmp::<C>(),
    ensures
        r == beats(Distance { sequence, cost: *cost }, *than),
{
    match than {
        Some(than) => sequence > than.sequence || (sequence == than.sequence && is_less(
            cost,
            &than.cost,
        )),
        None => true,
    }
}

/// The items that `keep` wants.
pub fn filtered<T, F: Fn(&T) -> bool>(items: Vec<T>, keep: F) -> (r: Vec<T>)
    requires
        forall|item: &T| call_requires(keep, (item,)),
    ensures
        forall|item: T| #[trigger]
            r@.contains(item) ==> items@.contains(item) && call_ensures(keep, (&item,), true),
        forall|item: T| #[trigger]
            items@.contains(item) ==> r@.contains(item) || call_ensures(keep, (&item,), false),
        items@.no_duplicates() ==> r@.no_duplicates(),
{
    let mut r = Vec::new();
    let ghost all = items@;
    let ghost mut n = 0;
    for item in it: items
        invariant
            it.seq() == all,
            it.index() == n,
            forall|item: &T| call_requires(keep, (item,)),
            forall|item: T| #[trigger]
                r@.contains(item) ==> all.take(n).contains(item) && call_ensures(
                    keep,
                    (&item,),
                    true,
                ),
            forall|item: T| #[trigger]
                all.take(n).contains(item) ==> r@.contains(item) || call_ensures(
                    keep,
                    (&item,),
                    false,
                ),
            all.no_duplicates() ==> r@.no_duplicates(),
    {
        assert(all.take(n + 1) =~= all.take(n).push(item));
        if keep(&item) {
            r.push(item);
        }
        proof {
            n = n + 1;
        }
    }
    assert(all.take(n) =~= all);
    r
}

impl<P: Policy> Destination<P> {
    /// True after every call.
    #[verifier::prophetic]
    pub open spec fn ok(self) -> bool {
        distinct(self.reports@) && follows_policy::<P>(self@)
    }

    pub fn new() -> (r: Self)
        ensures
            distinct(r.reports@),
            r@ == empty_table::<P::Link, P::Cost>(),
    {
        Destination {
            reports: Vec::new(),
            best_advertised: None,
            selected: None,
            hops: Vec::new(),
        }
    }

    /// What the router would advertise now.
    pub fn offer(&self) -> (r: Option<Distance<P::Cost>>)
        requires
            lawful_types::<P>(),
        ensures
            r == self@.offer(),
    {
        match &self.selected {
            Some(route) => Some(Distance { sequence: route.sequence, cost: copy(&route.cost) }),
            None => None,
        }
    }

    /// Takes in an event that is about this destination.
    #[verifier::loop_isolation(false)]
    pub fn turn(
        &mut self,
        node: &P::Node,
        event: &Event<P::Node, P::Link, P::Cost>,
        policy: &mut P,
    )
        requires
            lawful_types::<P>(),
            distinct(old(self).reports@),
            follows_policy::<P>(old(self)@),
        ensures
            final(self).ok(),
            table_step(*node, old(self)@, *event, final(self)@, choices(*old(policy))),
            only_selected(*old(policy), *final(policy)),
            !old(self)@.reconsiders(*event) ==> *final(policy) == *old(policy),
    {
        proof {
            copies_are_equal::<P>();
            reveal(vstd::laws_eq::obeys_concrete_eq);
        }
        let mut changed = matches!(event, Event::Reevaluate | Event::ReceiveUpdate { .. });
        // A new report takes the place of the old one.
        let mut new = None;
        if let Event::ReceiveUpdate { link, update, expires_at } = event {
            if let Some(distance) = &update.distance {
                let report = Report { distance: copy(distance), expires_at: *expires_at };
                new = Some((copy(link), report));
            }
        }
        let mut reports = Vec::new();
        core::mem::swap(&mut reports, &mut self.reports);
        let ghost all = reports@;
        let ghost seen = |n: int| Table { reports: by_key(all.take(n)), ..old(self)@ };
        let ghost mut n = 0;
        assert(event is ReceiveUpdate || seen(0).next_reports(*event) =~= Map::empty());
        for item in it: reports
            invariant
                it.seq() == all,
                it.index() == n,
                *self == (Destination { reports: self.reports, ..*old(self) }),
                distinct(self.reports@),
                by_key(self.reports@) == match new {
                    Some((link, _)) => seen(n).next_reports(*event).remove(link),
                    None => seen(n).next_reports(*event),
                },
                new matches Some((link, report)) ==> event matches Event::ReceiveUpdate {
                    link: from,
                    update,
                    expires_at,
                } && link == from && update.distance == Some(report.distance) && report.expires_at
                    == expires_at,
                changed == seen(n).reconsiders(*event),
        {
            let is_over = match event {
                Event::RemoveLink { link } | Event::ReceiveUpdate { link, .. } => item.0 == *link,
                Event::Expire { now } => item.1.expires_at <= *now,
                _ => false,
            };
            if !is_over {
                self.reports.push(item);
            } else {
                changed = true;
                if let Some(new) = new.take() {
                    self.reports.push(new);
                }
            }
            proof {
                next_item(all, n);
                let (last, now) = (seen(n), seen(n + 1));
                assert(by_key(self.reports@) =~= match new {
                    Some((link, _)) => now.next_reports(*event).remove(link),
                    None => now.next_reports(*event),
                });
                assert(last.reports =~= now.reports.remove(item.0));
                assert(event is ReceiveUpdate || last.next_reports(*event) =~= now.next_reports(
                    *event,
                ).remove(item.0));
                n = n + 1;
            }
        }
        if let Some(new) = new {
            self.reports.push(new);
        }
        assert(all.take(n) =~= all);
        assert(self@.reports =~= old(self)@.next_reports(*event));
        if changed {
            self.reconsider(node, policy);
        } else if let (Event::Advertise, Some(offer)) = (event, self.offer()) {
            if does_beat(offer.sequence, &offer.cost, &self.best_advertised) {
                self.best_advertised = Some(offer);
            }
            proof {
                let (policy, answers) = choose|policy: P, answers: Answers<P::Link, P::Cost>|
                    #[trigger] answered(policy, old(self)@, answers);
                advertising_keeps_hops(old(self)@, answers);
                assert(answered(policy, self@, answers));
            }
        }
    }

    /// The earliest of `first` and the times of the reports.
    #[verifier::loop_isolation(false)]
    pub fn next_expiry(&self, first: Option<u64>) -> (r: Option<u64>)
        requires
            distinct(self.reports@),
        ensures
            r matches Some(time) ==> self@.expires(time) || r == first,
            first is Some ==> r is Some && r.unwrap() <= first.unwrap(),
            forall|time: u64| #[trigger]
                self@.expires(time) ==> r is Some && r.unwrap() <= time,
    {
        let mut r = first;
        let ghost seen = |n: int| Table { reports: by_key(self.reports@.take(n)), ..self@ };
        let ghost mut n = 0;
        for i in 0..self.reports.len()
            invariant
                n == i,
                r matches Some(time) ==> seen(n).expires(time) || r == first,
                first is Some ==> r is Some && r.unwrap() <= first.unwrap(),
                forall|time: u64| #[trigger]
                    seen(n).expires(time) ==> r is Some && r.unwrap() <= time,
        {
            let time = self.reports[i].1.expires_at;
            proof {
                next_item(self.reports@, n);
                assert forall|t: u64| #[trigger]
                    seen(n + 1).expires(t) <==> seen(n).expires(t) || t == time by {
                    let (old, new) = (seen(n).reports, seen(n + 1).reports);
                    assert(new.contains_key(self.reports@[n].0));
                    assert(forall|l: P::Link| #[trigger]
                        old.contains_key(l) ==> new.contains_key(l));
                }
                n = n + 1;
            }
            if r.is_none() || time < r.unwrap() {
                r = Some(time);
            }
        }
        assert(self.reports@.take(n) =~= self.reports@);
        r
    }

    /// Writes down what to send about this destination. Requests go over every link whose report
    /// beats the offer, but not what was once advertised.
    #[verifier::loop_isolation(false)]
    pub fn tell(
        &self,
        node: &P::Node,
        request_forwards: u32,
        updates: &mut Vec<Update<P::Node, P::Cost>>,
        requests: &mut Vec<OutgoingRequest<P::Node, P::Link>>,
    )
        requires
            lawful_types::<P>(),
            distinct(self.reports@),
        ensures
            forall|u: Update<P::Node, P::Cost>| #[trigger]
                final(updates)@.contains(u) <==> old(updates)@.contains(u) || (u.destination
                    == *node && self@.announces(u.distance)),
            forall|r: OutgoingRequest<P::Node, P::Link>| #[trigger]
                final(requests)@.contains(r) <==> old(requests)@.contains(r) || (
                r.request.destination == *node && r.request.forwards == request_forwards
                    && self@.needs(r.link, r.request.sequence)),
    {
        let distance = self.offer();
        if distance.is_some() || self.best_advertised.is_some() {
            updates.push(Update { destination: copy(node), distance });
        }
        let offer = self.offer();
        let Some(best) = &self.best_advertised else {
            return ;
        };
        let ghost seen = |n: int| Table { reports: by_key(self.reports@.take(n)), ..self@ };
        for i in 0..self.reports.len()
            invariant
                distinct(self.reports@.take(i as int)),
                forall|r: OutgoingRequest<P::Node, P::Link>| #[trigger]
                    requests@.contains(r) <==> old(requests)@.contains(r) || (
                    r.request.destination == *node && r.request.forwards == request_forwards
                        && seen(i as int).needs(r.link, r.request.sequence)),
        {
            proof {
                next_item(self.reports@, i as int);
            }
            let (link, report) = &self.reports[i];
            let distance = &report.distance;
            if does_beat(distance.sequence, &distance.cost, &offer) && !does_beat(
                distance.sequence,
                &distance.cost,
                &self.best_advertised,
            ) && best.sequence < u64::MAX {
                let (destination, sequence) = (copy(node), best.sequence + 1);
                let request = Request { destination, sequence, forwards: request_forwards };
                requests.push(OutgoingRequest { link: copy(link), request });
            }
        }
        assert(self.reports@.take(self.reports.len() as int) =~= self.reports@);
    }

    /// Asks the policy again: first for the cost of each route, then for the selection.
    #[verifier::loop_isolation(false)]
    fn reconsider(&mut self, node: &P::Node, policy: &mut P)
        requires
            lawful_types::<P>(),
            distinct(old(self).reports@),
        ensures
            final(self).reports == old(self).reports,
            final(self).best_advertised == old(self).best_advertised,
            choices(*old(policy))(*node, old(self)@, final(self)@),
            only_selected(*old(policy), *final(policy)),
    {
        let mut routes: Vec<Route<P::Link, P::Cost>> = Vec::new();
        let mut current = None;
        let ghost mut answers: Answers<P::Link, P::Cost> = Map::empty();
        let ghost before = self@;
        let ghost seen = |i: int| Table { reports: by_key(self.reports@.take(i)), ..before };
        proof {
            copies_are_equal::<P>();
            reveal(vstd::laws_eq::obeys_concrete_eq);
        }
        for i in 0..self.reports.len()
            invariant
                self@ == before,
                *policy == *old(policy),
                distinct(self.reports@.take(i as int)),
                answers.dom() == seen(i as int).reports.dom(),
                forall|link: P::Link| #[trigger]
                    answers.contains_key(link) ==> call_ensures(
                        P::extend,
                        (policy, &link, &seen(i as int).reports[link].distance.cost),
                        answers[link],
                    ),
                forall|route: Route<P::Link, P::Cost>| #[trigger]
                    routes@.contains(route) <==> seen(i as int).selectable(answers, route),
                routes@.no_duplicates(),
                points_to(current, routes@, before.selected),
        {
            let (link, report) = &self.reports[i];
            let (sequence, reported) = (report.distance.sequence, &report.distance.cost);
            let answer = policy.extend(link, reported);
            proof {
                next_item(self.reports@, i as int);
                answers = answers.insert(*link, answer);
                assert(answers.dom() =~= seen(i + 1).reports.dom());
            }
            if let Some(cost) = answer {
                if is_less(reported, &cost) && does_beat(sequence, reported, &self.best_advertised) {
                    if let Some(selected) = &self.selected {
                        if selected.link == *link {
                            current = Some(routes.len());
                        }
                    }
                    let (link, reported) = (copy(link), copy(reported));
                    routes.push(Route { link, sequence, reported, cost });
                }
            }
        }
        self.selected =
        match policy.select(node, current, &routes) {
            Some(i) if i < routes.len() => Some(copy(&routes[i])),
            _ => None,
        };
        let offer = self.offer();
        self.hops = filtered(
            routes,
            |route: &Route<P::Link, P::Cost>| -> (r: bool)
                requires
                    lawful_types::<P>(),
                ensures
                    r == beats(reported(*route), offer),
                { does_beat(route.sequence, &route.reported, &offer) },
        );
        proof {
            assert(self.reports@.take(self.reports.len() as int) =~= self.reports@);
            assert(self@.selected matches Some(route) ==> routes@.contains(route));
            assert forall|route: Route<P::Link, P::Cost>| #[trigger]
                self.hops@.contains(route) <==> self@.safe(answers, route) by {
                assert(routes@.contains(route) <==> before.selectable(answers, route));
            }
            assert(answered(*old(policy), self@, answers));
        }
    }
}

} // verus!
