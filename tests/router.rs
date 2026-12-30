//! One router on its own.
use root::{Distance, Limits, OutgoingRequest, Policy, Request, Route, Router, Update};

/// Answers whatever the test wants.
#[derive(Default)]
struct Scripted {
    /// What a link adds to the cost.
    adds: i64,
    /// None: the cheapest route.
    choice: Option<Option<usize>>,
    /// A link without a cost.
    refused: Option<u32>,
    /// What `select` saw last.
    current: Option<u32>,
}

impl Policy for Scripted {
    type Node = char;
    type Link = u32;
    type Cost = i64;

    fn zero(&self) -> i64 {
        0
    }

    fn extend(&self, link: &u32, cost: &i64) -> Option<i64> {
        cost.checked_add(self.adds)
            .filter(|_| self.refused != Some(*link))
    }

    fn select(
        &mut self,
        _: &char,
        current: Option<usize>,
        routes: &[Route<u32, i64>],
    ) -> Option<usize> {
        self.current = current.map(|i| routes[i].link);
        self.choice
            .unwrap_or_else(|| (0..routes.len()).min_by_key(|&i| routes[i].cost))
    }
}

const NEVER: u64 = u64::MAX;

fn router(sequence: u64) -> Router<Scripted> {
    let limits = Limits {
        destinations: 2,
        request_forwards: 3,
    };
    let mut router = Router::new(
        'a',
        sequence,
        Scripted {
            adds: 1,
            ..Scripted::default()
        },
        limits,
    );
    router.add_link(1);
    router.add_link(2);
    router
}

fn update(destination: char, sequence: u64, cost: i64) -> Update<char, i64> {
    Update {
        destination,
        distance: Some(Distance { sequence, cost }),
    }
}

fn withdrawal(destination: char) -> Update<char, i64> {
    Update {
        destination,
        distance: None,
    }
}

fn links(router: &Router<Scripted>, destination: char) -> Vec<u32> {
    router
        .next_hops(&destination)
        .iter()
        .map(|hop| hop.link)
        .collect()
}

#[test]
fn all_safe_hops_are_listed_with_their_costs() {
    let mut a = router(0);
    a.receive_update(&1, update('d', 0, 4), NEVER);
    a.receive_update(&2, update('d', 0, 5), NEVER);
    // The offer is 5. The neighbour behind link 2 is no closer than that.
    assert_eq!(
        a.next_hops(&'d'),
        [Route {
            link: 1,
            sequence: 0,
            reported: 4,
            cost: 5
        }]
    );
    a.receive_update(&2, update('d', 0, 3), NEVER);
    assert_eq!(a.selected(&'d').unwrap().link, 2);
    assert_eq!(links(&a, 'd'), [2]);
    a.receive_update(&1, update('d', 0, 3), NEVER);
    assert_eq!(links(&a, 'd'), [1, 2]);
    // Advertising takes no hop away.
    a.advertise();
    assert_eq!(links(&a, 'd'), [1, 2]);
}

#[test]
fn what_was_advertised_is_never_forgotten() {
    let mut a = router(0);
    a.receive_update(&1, update('d', 0, 4), NEVER);
    assert!(a.advertise().updates.contains(&update('d', 0, 5)));
    a.receive_update(&1, withdrawal('d'), NEVER);
    assert!(a.advertise().updates.contains(&withdrawal('d')));
    assert_eq!(
        a.best_advertised(&'d'),
        Some(&Distance {
            sequence: 0,
            cost: 5
        })
    );
    // Neither time nor a new link helps an old report.
    a.expire(NEVER);
    a.remove_link(&1);
    a.add_link(3);
    a.receive_update(&3, update('d', 0, 5), NEVER);
    assert!(links(&a, 'd').is_empty());
    let request = Request {
        destination: 'd',
        sequence: 1,
        forwards: 3,
    };
    assert_eq!(
        a.advertise().requests,
        [OutgoingRequest { link: 3, request }]
    );
    // A new number does.
    a.receive_update(&3, update('d', 1, 50), NEVER);
    assert_eq!(links(&a, 'd'), [3]);
    assert!(a.advertise().requests.is_empty());
}

#[test]
fn a_hop_that_is_missing_only_because_of_the_past_is_asked_for() {
    let mut a = router(0);
    a.receive_update(&1, update('d', 0, 1), NEVER);
    a.advertise();
    a.receive_update(&2, update('d', 0, 4), NEVER);
    // Link 2 is no way to go at an offer of 2, whatever the number.
    assert!(a.advertise().requests.is_empty());
    a.policy_mut().adds = 10;
    a.reevaluate();
    assert_eq!(links(&a, 'd'), [1]);
    let request = Request {
        destination: 'd',
        sequence: 1,
        forwards: 3,
    };
    assert_eq!(
        a.advertise().requests,
        [OutgoingRequest { link: 2, request }]
    );
}

#[test]
fn nothing_is_asked_over_a_link_that_the_policy_refuses() {
    let mut a = router(0);
    a.receive_update(&1, update('d', 0, 1), NEVER);
    a.advertise();
    a.remove_link(&1);
    a.policy_mut().refused = Some(2);
    a.receive_update(&2, update('d', 0, 4), NEVER);
    assert!(a.advertise().requests.is_empty());
    a.policy_mut().refused = None;
    a.reevaluate();
    assert_eq!(a.advertise().requests.len(), 1);
}

#[test]
fn a_late_update_changes_nothing() {
    let mut a = router(0);
    a.receive_update(&1, update('d', 7, 4), 100);
    a.advertise();
    a.receive_update(&1, update('d', 6, 1), 200);
    assert_eq!(a.selected(&'d').unwrap().sequence, 7);
    assert_eq!(a.next_expiry(), Some(100));
    // Other links have their own reports.
    a.receive_update(&2, update('d', 6, 1), 200);
    assert_eq!(a.next_expiry(), Some(100));
    a.expire(100);
    assert_eq!(a.next_expiry(), Some(200));
}

#[test]
fn a_lower_number_counts_after_a_restart() {
    let mut a = router(0);
    a.receive_update(&1, update('d', 9, 0), NEVER);
    // Not advertised yet, so nothing stands against the lower number over a new link.
    a.remove_link(&1);
    a.add_link(3);
    a.receive_update(&3, update('d', 0, 0), NEVER);
    assert_eq!(links(&a, 'd'), [3]);
    a.receive_update(&3, withdrawal('d'), NEVER);
    a.receive_update(&3, update('d', 0, 0), NEVER);
    assert_eq!(links(&a, 'd'), [3]);
}

#[test]
fn links_come_once_and_go() {
    let mut a = router(0);
    a.add_link(1);
    a.receive_update(&1, update('d', 0, 4), NEVER);
    a.add_link(1);
    assert_eq!(links(&a, 'd'), [1]);
    a.remove_link(&1);
    assert!(!a.has_link(&1) && a.has_link(&2));
    assert!(links(&a, 'd').is_empty() && a.next_expiry().is_none());
    a.receive_update(&1, update('d', 0, 4), NEVER);
    assert!(links(&a, 'd').is_empty());
}

#[test]
fn only_what_was_advertised_keeps_its_place() {
    let mut a = router(0);
    a.receive_update(&1, update('d', 0, 4), NEVER);
    a.advertise();
    a.receive_update(&1, update('e', 0, 4), 50);
    a.expire(50);
    assert_eq!(a.destinations(), [&'d']);
    a.receive_update(&1, update('f', 0, 4), NEVER);
    assert_eq!(links(&a, 'f'), [1]);
    a.receive_update(&1, withdrawal('f'), NEVER);
    a.receive_update(&1, update('g', 0, 4), NEVER);
    a.remove_link(&1);
    assert_eq!(a.destinations(), [&'d']);
    assert!(a.best_advertised(&'d').is_some());
}

#[test]
fn a_policy_that_answers_nonsense_only_loses_routes() {
    let mut a = router(0);
    a.receive_update(&1, update('d', 0, 4), NEVER);
    for adds in [0, -3] {
        a.policy_mut().adds = adds;
        a.reevaluate();
        assert!(a.selected(&'d').is_none() && links(&a, 'd').is_empty());
    }
    a.policy_mut().adds = 1;
    a.policy_mut().choice = Some(Some(99));
    a.reevaluate();
    assert!(a.selected(&'d').is_none());
    assert_eq!(a.advertise().updates, [update('a', 0, 0)]);
}

#[test]
fn a_route_for_own_packets_is_not_advertised() {
    let mut a = router(0);
    a.policy_mut().choice = Some(None);
    a.receive_update(&1, update('d', 0, 4), NEVER);
    a.receive_update(&2, update('d', 0, 40), NEVER);
    assert_eq!(links(&a, 'd'), [1, 2]);
    let send = a.advertise();
    assert_eq!(send.updates, [update('a', 0, 0)]);
    assert!(send.requests.is_empty());
}

#[test]
fn the_policy_learns_which_route_was_selected() {
    let mut a = router(0);
    a.receive_update(&1, update('d', 0, 4), NEVER);
    assert_eq!(a.policy().current, None);
    a.receive_update(&2, update('d', 0, 2), NEVER);
    assert_eq!(a.policy().current, Some(1));
    a.reevaluate();
    assert_eq!(a.policy().current, Some(2));
    a.remove_link(&2);
    assert_eq!(a.policy().current, None);
    assert_eq!(a.selected(&'d').unwrap().link, 1);
}

#[test]
fn routes_expire() {
    let mut a = router(0);
    assert_eq!(a.next_expiry(), None);
    a.receive_update(&1, update('d', 0, 4), 100);
    a.receive_update(&2, update('d', 0, 4), 50);
    assert_eq!(a.next_expiry(), Some(50));
    a.expire(49);
    assert_eq!(links(&a, 'd'), [1, 2]);
    a.expire(50);
    assert_eq!(links(&a, 'd'), [1]);
    // A new update counts longer.
    a.receive_update(&1, update('d', 0, 4), 200);
    a.expire(100);
    assert_eq!(links(&a, 'd'), [1]);
    a.expire(200);
    assert!(links(&a, 'd').is_empty());
    assert_eq!(a.next_expiry(), None);
}

#[test]
fn a_request_raises_the_own_number_by_one() {
    let request = |sequence| Request {
        destination: 'a',
        sequence,
        forwards: 0,
    };
    let mut a = router(5);
    a.receive_request(&1, &request(5));
    assert_eq!(a.sequence(), 5);
    a.receive_request(&1, &request(u64::MAX));
    assert_eq!(a.sequence(), 6);
    a.receive_request(&9, &request(u64::MAX)); // no such link
    assert_eq!(a.sequence(), 6);
    let mut last = router(u64::MAX);
    last.receive_request(&1, &request(u64::MAX));
    assert_eq!(last.sequence(), u64::MAX);
}

#[test]
fn after_the_highest_number_nothing_is_asked() {
    let mut a = router(0);
    a.receive_update(&1, update('d', u64::MAX, 4), NEVER);
    a.advertise();
    a.receive_update(&1, update('d', u64::MAX, 9), NEVER);
    assert!(links(&a, 'd').is_empty());
    assert!(a.advertise().requests.is_empty());
}

#[test]
fn a_request_follows_the_selected_route() {
    let mut a = router(0);
    a.receive_update(&1, update('d', 3, 4), NEVER);
    let request = |sequence, forwards| Request {
        destination: 'd',
        sequence,
        forwards,
    };
    let passed = Some(OutgoingRequest {
        link: 1,
        request: request(4, 1),
    });
    assert_eq!(a.receive_request(&2, &request(4, 2)), passed);
    // It may go no further, the route is new enough, or it came from there.
    assert_eq!(a.receive_request(&2, &request(4, 0)), None);
    assert_eq!(a.receive_request(&2, &request(3, 2)), None);
    assert_eq!(a.receive_request(&1, &request(4, 2)), None);
    // Another hop helps with the last one.
    a.receive_update(&2, update('d', 3, 4), NEVER);
    assert_eq!(a.selected(&'d').unwrap().link, 1);
    let around = Some(OutgoingRequest {
        link: 2,
        request: request(4, 1),
    });
    assert_eq!(a.receive_request(&1, &request(4, 2)), around);
    assert_eq!(a.receive_request(&1, &request(4, 0)), None);
    assert_eq!(a.receive_request(&2, &request(4, 2)), passed);
    assert_eq!(a.receive_request(&9, &request(4, 2)), None); // no such link
}

#[test]
fn updates_that_do_not_count() {
    let mut a = router(0);
    a.receive_update(&9, update('d', 0, 4), NEVER); // no such link
    a.receive_update(&1, update('a', 9, 4), NEVER); // about itself
    a.receive_update(&1, withdrawal('z'), NEVER); // never known
    assert!(a.destinations().is_empty());
    // There is room for two.
    for destination in ['f', 'd', 'e'] {
        a.receive_update(&1, update(destination, 0, 4), NEVER);
    }
    assert_eq!(a.destinations(), [&'d', &'f']);
    assert!(links(&a, 'e').is_empty());
}
