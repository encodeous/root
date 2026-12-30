//! Several routers whose messages the test delivers, loses, repeats and delays.
use root::{Limits, OutgoingRequest, Policy, Request, Route, Router, Update};
use std::collections::{BTreeMap, BTreeSet};

/// The cost first, and then the count of links. So a link may cost 0.
type Cost = (u32, u32);

#[derive(Default)]
struct Cheapest {
    costs: BTreeMap<usize, u32>,
    selects_nothing: bool,
}

impl Policy for Cheapest {
    type Node = usize;
    type Link = usize;
    type Cost = Cost;

    fn zero(&self) -> Cost {
        (0, 0)
    }

    fn extend(&self, link: &usize, cost: &Cost) -> Option<Cost> {
        Some((
            cost.0.checked_add(*self.costs.get(link)?)?,
            cost.1.checked_add(1)?,
        ))
    }

    fn select(
        &mut self,
        _: &usize,
        _: Option<usize>,
        routes: &[Route<usize, Cost>],
    ) -> Option<usize> {
        (0..routes.len())
            .filter(|_| !self.selects_nothing)
            .min_by_key(|&i| routes[i].cost)
    }
}

#[derive(Clone)]
enum Message {
    Update(Update<usize, Cost>),
    Request(Request<usize>),
}

/// A message on its way to a node over a link.
#[derive(Clone)]
struct Packet {
    to: usize,
    link: usize,
    message: Message,
}

struct Network {
    routers: BTreeMap<usize, Router<Cheapest>>,
    /// Both ends of a link use the same name.
    links: BTreeMap<usize, (usize, usize)>,
}

const LIMITS: Limits = Limits {
    destinations: 10,
    request_forwards: 10,
};

impl Network {
    fn new(links: &[(usize, usize, u32)]) -> Self {
        Self::with_limits(links, LIMITS)
    }

    fn with_limits(links: &[(usize, usize, u32)], limits: Limits) -> Self {
        let mut network = Network {
            routers: BTreeMap::new(),
            links: BTreeMap::new(),
        };
        for (name, &(a, b, cost)) in links.iter().enumerate() {
            for node in [a, b] {
                network
                    .routers
                    .entry(node)
                    .or_insert_with(|| Router::new(node, 0, Cheapest::default(), limits));
            }
            network.connect(name, a, b, cost);
        }
        network
    }

    fn at(&mut self, node: usize) -> &mut Router<Cheapest> {
        self.routers.get_mut(&node).unwrap()
    }

    fn connect(&mut self, name: usize, a: usize, b: usize, cost: u32) {
        self.links.insert(name, (a, b));
        for node in [a, b] {
            self.at(node).policy_mut().costs.insert(name, cost);
            self.at(node).add_link(name);
        }
    }

    fn disconnect(&mut self, name: usize) {
        let (a, b) = self.links.remove(&name).unwrap();
        for node in [a, b] {
            self.at(node).remove_link(&name);
        }
    }

    fn set_cost(&mut self, name: usize, cost: u32) {
        let (a, b) = self.links[&name];
        for node in [a, b] {
            self.at(node).policy_mut().costs.insert(name, cost);
            self.at(node).reevaluate();
        }
    }

    fn packet(&self, from: usize, link: usize, message: Message) -> Packet {
        let (a, b) = self.links[&link];
        Packet {
            to: if from == a { b } else { a },
            link,
            message,
        }
    }

    /// Every node advertises.
    fn advertise(&mut self) -> Vec<Packet> {
        let mut sent = Vec::new();
        for node in self.routers.keys().copied().collect::<Vec<_>>() {
            let send = self.at(node).advertise();
            for (&link, _) in self
                .links
                .iter()
                .filter(|(_, ends)| ends.0 == node || ends.1 == node)
            {
                for update in &send.updates {
                    sent.push(self.packet(node, link, Message::Update(update.clone())));
                }
            }
            for OutgoingRequest { link, request } in send.requests {
                sent.push(self.packet(node, link, Message::Request(request)));
            }
        }
        sent
    }

    /// Returns the request that is passed on.
    fn deliver(&mut self, packet: Packet) -> Option<Packet> {
        let Packet { to, link, message } = packet;
        match message {
            Message::Update(update) => {
                self.at(to).receive_update(&link, update, u64::MAX);
                None
            }
            Message::Request(request) => {
                let next = self.at(to).receive_request(&link, &request)?;
                Some(self.packet(to, next.link, Message::Request(next.request)))
            }
        }
    }

    /// Every node advertises. Then all updates arrive, and then all requests.
    fn rounds(&mut self, count: usize) {
        for _ in 0..count {
            let (updates, requests): (Vec<_>, Vec<_>) = self
                .advertise()
                .into_iter()
                .partition(|packet| matches!(packet.message, Message::Update(_)));
            for packet in updates.into_iter().chain(requests) {
                let mut next = Some(packet);
                while let Some(packet) = next {
                    next = self.deliver(packet);
                }
                self.assert_no_loop();
            }
        }
    }

    /// The other end and the cost of the selected route.
    fn route(&self, from: usize, to: usize) -> Option<(usize, u32)> {
        let route = self.routers[&from].selected(&to)?;
        let (a, b) = self.links[&route.link];
        Some((if from == a { b } else { a }, route.cost.0))
    }

    fn has_loop(&self) -> bool {
        self.routers.keys().any(|&destination| {
            // Take away nodes that lead to none of those left. What stays goes in a circle.
            let mut left: BTreeSet<usize> = self.routers.keys().copied().collect();
            loop {
                let ends: Vec<usize> = left
                    .iter()
                    .copied()
                    .filter(|&node| {
                        !self
                            .hops(node, destination)
                            .any(|next| left.contains(&next))
                    })
                    .collect();
                if ends.is_empty() {
                    return !left.is_empty();
                }
                ends.iter().for_each(|node| {
                    left.remove(node);
                });
            }
        })
    }

    /// Where packets can go from here: the other end has to have the link as well.
    fn hops(&self, node: usize, destination: usize) -> impl Iterator<Item = usize> + '_ {
        self.routers[&node]
            .next_hops(&destination)
            .iter()
            .filter_map(move |hop| {
                let (a, b) = *self.links.get(&hop.link)?;
                let next = if node == a { b } else { a };
                self.routers[&next].has_link(&hop.link).then_some(next)
            })
    }

    fn assert_no_loop(&self) {
        assert!(!self.has_loop());
    }
}

fn five_nodes() -> Network {
    Network::new(&[
        (1, 2, 2),
        (1, 3, 1),
        (2, 3, 4),
        (2, 4, 5),
        (3, 4, 100),
        (3, 5, 8),
        (4, 5, 1),
    ])
}

#[test]
fn the_cheapest_paths_are_found() {
    let mut network = five_nodes();
    network.rounds(5);
    assert_eq!(network.route(1, 5), Some((2, 8)));
    assert_eq!(network.route(1, 3), Some((3, 1)));
    assert_eq!(network.route(3, 4), Some((1, 8)));
}

#[test]
fn a_cheaper_link_is_used() {
    let mut network = five_nodes();
    network.rounds(5);
    network.set_cost(5, 1);
    network.rounds(2);
    assert_eq!(network.route(1, 5), Some((3, 2)));
}

#[test]
fn a_lost_link_is_repaired() {
    let mut network = five_nodes();
    network.rounds(5);
    network.disconnect(3);
    network.assert_no_loop();
    network.rounds(6);
    assert_eq!(network.route(1, 5), Some((3, 9)));
    assert_eq!(network.route(2, 4), Some((1, 12)));
    // And back again, under the same name: nobody has started again.
    network.connect(3, 2, 4, 5);
    network.rounds(5);
    assert_eq!(network.route(1, 5), Some((2, 8)));
}

#[test]
fn a_higher_cost_needs_a_new_number() {
    let mut network = five_nodes();
    network.rounds(5);
    network.set_cost(4, 1);
    network.rounds(3);
    assert_eq!(network.route(1, 4), Some((3, 2)));
    network.set_cost(4, 6);
    network.rounds(6);
    assert_eq!(network.route(1, 4), Some((2, 7)));
    assert_eq!(network.route(3, 4), Some((4, 6)));
}

#[test]
fn a_destination_that_is_gone_has_no_route() {
    let mut network = Network::new(&[(1, 2, 1), (2, 3, 1), (1, 3, 1), (3, 4, 1)]);
    network.rounds(4);
    assert_eq!(network.route(1, 4), Some((3, 2)));
    network.disconnect(3);
    network.rounds(4);
    assert!([1, 2, 3]
        .iter()
        .all(|&node| network.routers[&node].next_hops(&4).is_empty()));
}

#[test]
fn links_without_cost_are_fine() {
    let mut network = Network::new(&[(1, 2, 0), (2, 3, 0), (1, 3, 0), (3, 4, 0)]);
    network.rounds(4);
    assert_eq!(network.route(1, 4), Some((3, 0)));
}

/// Loses a third of all messages, repeats some, and delivers them late and in the wrong order.
/// The pattern is fixed.
#[test]
fn bad_delivery_makes_no_loop() {
    let mut network = five_nodes();
    let mut on_the_way: Vec<Packet> = Vec::new();
    for turn in 0..60 {
        on_the_way.extend(network.advertise());
        match turn {
            10 => network.set_cost(3, 50),
            20 => network.disconnect(6),
            30 => network.set_cost(0, 30),
            40 => network.connect(6, 4, 5, 3),
            50 => network.set_cost(3, 1),
            _ => {}
        }
        for step in 0..on_the_way.len() / 2 {
            let i = (step * 37 + turn * 11) % on_the_way.len();
            let packet = match (step + turn) % 3 {
                0 => {
                    on_the_way.swap_remove(i);
                    continue;
                }
                1 => on_the_way[i].clone(),
                _ => on_the_way.swap_remove(i),
            };
            // The other end drops what comes over a link that it doesn't have.
            if network.links.contains_key(&packet.link) {
                on_the_way.extend(network.deliver(packet));
                network.assert_no_loop();
            }
        }
    }
    network.rounds(10);
    let mut fresh = five_nodes();
    for (link, cost) in [(3, 1), (0, 30), (6, 3)] {
        fresh.set_cost(link, cost);
    }
    fresh.rounds(10);
    // Nobody has a reason to ask for newer numbers any more.
    let sent = network.advertise();
    assert!(sent
        .iter()
        .all(|packet| matches!(packet.message, Message::Update(_))));
    for from in 1..=5 {
        for to in (1..=5).filter(|&to| to != from) {
            assert_eq!(
                network.route(from, to).unwrap().1,
                fresh.route(from, to).unwrap().1
            );
        }
    }
}

/// Every third update from 3 to 2 comes again two rounds later, when 2 has a newer one.
#[test]
fn late_updates_take_no_route_away() {
    let mut network = Network::new(&[(1, 2, 1), (2, 3, 1), (1, 3, 1)]);
    network.rounds(3);
    network.disconnect(2);
    let mut late = Vec::new();
    for round in 0..60 {
        if round % 3 == 0 {
            let sequence = network.routers[&3].sequence();
            let update = Update {
                destination: 3,
                distance: Some(root::Distance {
                    sequence,
                    cost: (0, 0),
                }),
            };
            late.push(network.packet(3, 1, Message::Update(update)));
        }
        network.rounds(1);
        if round % 3 == 2 {
            for packet in late.drain(..) {
                network.deliver(packet);
            }
        }
        if round >= enough(3) {
            assert_eq!(network.route(1, 3), Some((2, 2)));
        }
    }
    assert_eq!(network.routers[&3].sequence(), 1);
}

/// Node 2 forgets that it was 1's way to 3. Its link to 3 is gone.
fn restart_of_the_middle(new_name: usize) -> Network {
    let mut network = Network::new(&[(1, 2, 1), (2, 3, 1)]);
    network.rounds(3);
    assert_eq!(network.route(1, 3), Some((2, 2)));
    network.disconnect(1);
    network
        .routers
        .insert(2, Router::new(2, 0, Cheapest::default(), LIMITS));
    if new_name != 0 {
        network.links.remove(&0);
        // Before 1 has noticed anything, 2 refuses its packets.
        network.assert_no_loop();
        network.at(1).remove_link(&0);
    }
    network.connect(new_name, 1, 2, 1);
    let sent = network.advertise();
    for packet in sent.into_iter().filter(|packet| packet.to == 2) {
        network.deliver(packet);
    }
    network
}

#[test]
fn a_restart_with_new_link_names_is_safe() {
    let mut network = restart_of_the_middle(7);
    network.assert_no_loop();
    network.rounds(3);
    assert_eq!(network.route(1, 3), None);
    network.connect(8, 2, 3, 1);
    network.rounds(6);
    assert_eq!(network.route(1, 3), Some((2, 2)));
}

/// Why the rule is there.
#[test]
fn a_restart_with_old_link_names_can_make_a_loop() {
    assert!(restart_of_the_middle(0).has_loop());
}

#[test]
fn a_destination_that_starts_again_is_found() {
    let mut network = Network::new(&[(1, 2, 1), (2, 3, 1)]);
    network.at(3).receive_request(
        &1,
        &Request {
            destination: 3,
            sequence: 1,
            forwards: 0,
        },
    );
    network.rounds(4);
    assert_eq!(network.routers[&1].selected(&3).unwrap().sequence, 1);
    // Its number begins at 0 again, so the others have to ask.
    network.disconnect(1);
    network
        .routers
        .insert(3, Router::new(3, 0, Cheapest::default(), LIMITS));
    network.connect(9, 2, 3, 1);
    network.rounds(8);
    assert_eq!(network.route(1, 3), Some((2, 2)));
}

/// How many rounds recovery takes at most, by the proof.
fn enough(routers: usize) -> usize {
    routers * (routers + 2)
}

#[test]
fn numbers_need_room() {
    for (number, found) in [(u64::MAX - 1, true), (u64::MAX, false)] {
        let mut network = Network::new(&[(1, 2, 1), (2, 3, 1), (1, 3, 1)]);
        let router = Router::new(3, number, Cheapest::default(), LIMITS);
        for name in [1, 2] {
            network.at(3).remove_link(&name);
        }
        network.routers.insert(3, router);
        network.connect(1, 2, 3, 1);
        network.connect(2, 1, 3, 1);
        network.rounds(3);
        network.disconnect(2);
        network.rounds(enough(3));
        assert_eq!(network.route(1, 3).is_some(), found);
    }
}

/// Node 1 loses its link to 4. The way around needs a new number, and the request for it has to
/// pass 2 and 3.
fn the_long_way_is_left(request_forwards: u32) -> Option<(usize, u32)> {
    let limits = Limits {
        destinations: 3,
        request_forwards,
    };
    let links = [(1, 4, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1)];
    let mut network = Network::with_limits(&links, limits);
    network.rounds(4);
    network.disconnect(0);
    network.rounds(enough(4));
    let route = network.route(1, 4);
    network.rounds(100);
    assert_eq!(network.route(1, 4), route);
    route
}

#[test]
fn requests_must_come_far_enough() {
    // Two less than there are routers is enough, and one less than that is not.
    assert_eq!(the_long_way_is_left(2), Some((2, 3)));
    assert_eq!(the_long_way_is_left(1), None);
}

#[test]
fn a_policy_that_selects_nothing_cuts_others_off() {
    let mut network = Network::new(&[(1, 2, 1), (2, 3, 1)]);
    network.at(2).policy_mut().selects_nothing = true;
    network.rounds(enough(3));
    assert_eq!(network.route(1, 3), None);
}

#[test]
fn a_destination_that_starts_again_with_a_lower_number_is_not_found_in_time() {
    for (number, found) in [(20, true), (0, false)] {
        let mut network = Network::new(&[(1, 2, 1), (2, 3, 1)]);
        for sequence in 1..=20 {
            let (destination, forwards) = (3, 0);
            network.at(3).receive_request(
                &1,
                &Request {
                    destination,
                    sequence,
                    forwards,
                },
            );
        }
        network.rounds(3);
        network.disconnect(1);
        let router = Router::new(3, number, Cheapest::default(), LIMITS);
        network.routers.insert(3, router);
        network.connect(9, 2, 3, 1);
        network.rounds(enough(3));
        assert_eq!(network.route(1, 3).is_some(), found);
    }
}
