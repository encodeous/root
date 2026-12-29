//! Three nodes find the cheapest path. Then a link goes, and then a node falls silent.
//!
//!     cargo run --example simple
use root::{Limits, OutgoingRequest, Policy, Route, Router};
use std::collections::{BTreeMap, VecDeque};

type Node = char;
/// Both ends of a link use the same name here.
type Link = &'static str;

const LINKS: [(Link, Node, Node, u32); 3] = [
    ("ab", 'A', 'B', 2),
    ("bd", 'B', 'D', 3),
    ("ad", 'A', 'D', 9),
];

/// Every node advertises once in so many seconds.
const INTERVAL: u64 = 10;
/// A route outlives three intervals, so two updates in a row may be lost.
const LIFETIME: u64 = 3 * INTERVAL + INTERVAL / 2;

/// Costs add up, and the cheapest route wins.
struct Cheapest;

impl Policy for Cheapest {
    type Node = Node;
    type Link = Link;
    type Cost = u32;

    fn zero(&self) -> u32 {
        0
    }

    fn extend(&self, link: &Link, cost: &u32) -> Option<u32> {
        let (.., weight) = LINKS.into_iter().find(|l| l.0 == *link)?;
        cost.checked_add(weight)
    }

    fn select(&mut self, _: &Node, _: Option<usize>, routes: &[Route<Link, u32>]) -> Option<usize> {
        (0..routes.len()).min_by_key(|&i| routes[i].cost)
    }
}

fn other_end(link: Link, node: Node) -> Node {
    let (_, a, b, _) = LINKS.into_iter().find(|l| l.0 == link).unwrap();
    if node == a {
        b
    } else {
        a
    }
}

struct Network {
    now: u64,
    routers: BTreeMap<Node, Router<Cheapest>>,
}

impl Network {
    fn new() -> Self {
        let limits = Limits {
            destinations: 2,
            request_forwards: 1,
        };
        let mut routers = BTreeMap::new();
        for node in ['A', 'B', 'D'] {
            let mut router = Router::new(node, 0, Cheapest, limits);
            for (link, a, b, _) in LINKS {
                if node == a || node == b {
                    router.add_link(link);
                }
            }
            routers.insert(node, router);
        }
        Network { now: 0, routers }
    }

    /// Time passes, and every node advertises. A real node would encode and send this.
    fn round(&mut self) {
        self.now += INTERVAL;
        let mut updates = Vec::new();
        let mut requests = VecDeque::new();
        for (&from, router) in &mut self.routers {
            router.expire(self.now);
            let send = router.advertise();
            // Updates go over every link, and each request over its own.
            for (link, ..) in LINKS.into_iter().filter(|l| router.has_link(&l.0)) {
                updates.push((other_end(link, from), link, send.updates.clone()));
            }
            requests.extend(send.requests.into_iter().map(|request| (from, request)));
        }
        for (to, link, updates) in updates {
            if let Some(router) = self.routers.get_mut(&to) {
                for update in updates {
                    router.receive_update(&link, update, self.now + LIFETIME);
                }
            }
        }
        while let Some((from, OutgoingRequest { link, request })) = requests.pop_front() {
            let to = other_end(link, from);
            if let Some(router) = self.routers.get_mut(&to) {
                let pass_on = router.receive_request(&link, &request);
                requests.extend(pass_on.map(|request| (to, request)));
            }
        }
    }

    /// The way of a packet. Each node looks up its hops when the packet is there.
    fn way(&self, from: Node, to: Node) -> String {
        let mut way = String::from(from);
        let mut at = from;
        loop {
            let Some(router) = self.routers.get(&at) else {
                return way + " (silent)";
            };
            if at == to {
                return way;
            }
            let hops = router.next_hops(&to);
            let Some(hop) = hops.iter().min_by_key(|hop| hop.cost) else {
                return way + " (no route)";
            };
            at = other_end(hop.link, at);
            way = format!("{way} -> {at}");
        }
    }

    fn rounds(&mut self, count: usize) {
        for _ in 0..count {
            self.round();
            let [a, b] = ['A', 'B'].map(|from| self.way(from, 'D'));
            println!("{:4} s: {a:20} {b}", self.now);
        }
    }
}

fn main() {
    let mut network = Network::new();
    network.rounds(3);

    println!("The link between B and D goes, and both notice.");
    for node in ['B', 'D'] {
        network.routers.get_mut(&node).unwrap().remove_link(&"bd");
    }
    // The other way costs more than B once advertised. It is safe only with a newer sequence
    // number, so B asks D for one.
    network.rounds(4);

    println!("D falls silent, and nobody notices until the routes expire.");
    network.routers.remove(&'D');
    network.rounds(4);
}
