//! A node with several ways to one destination. It changes its advertised route only for a clear
//! gain, and spreads its flows over all hops that cost little more than the best one.
//!
//!     cargo run --example multipath
use root::{Distance, Limits, Policy, Route, Router, Update};
use std::collections::BTreeMap;

type Link = u8;

struct Steady {
    costs: BTreeMap<Link, u32>,
    /// Another route has to be this much cheaper than the current one.
    gain: u32,
}

impl Policy for Steady {
    type Node = &'static str;
    type Link = Link;
    /// The cost first, and then the count of links.
    type Cost = (u32, u32);

    fn zero(&self) -> (u32, u32) {
        (0, 0)
    }

    fn extend(&self, link: &Link, (cost, links): &(u32, u32)) -> Option<(u32, u32)> {
        Some((
            cost.checked_add(*self.costs.get(link)?)?,
            links.checked_add(1)?,
        ))
    }

    fn select(
        &mut self,
        _: &&'static str,
        current: Option<usize>,
        routes: &[Route<Link, (u32, u32)>],
    ) -> Option<usize> {
        let best = (0..routes.len()).min_by_key(|&i| routes[i].cost)?;
        match current {
            Some(i) if routes[best].cost.0.saturating_add(self.gain) >= routes[i].cost.0 => Some(i),
            _ => Some(best),
        }
    }
}

/// Which hops to spread flows over. All hops are safe, so this is only about cost.
struct Spread {
    /// A hop comes into use if it costs at most this much more than the best one.
    margin: u32,
    /// A hop that is in use stays until it costs this much more.
    keep: u32,
    in_use: Vec<Link>,
}

impl Spread {
    fn update(&mut self, hops: &[Route<Link, (u32, u32)>]) {
        let best = hops.iter().map(|hop| hop.cost.0).min().unwrap_or(0);
        let before = std::mem::take(&mut self.in_use);
        for hop in hops {
            let margin = if before.contains(&hop.link) {
                self.keep
            } else {
                self.margin
            };
            if hop.cost.0 - best <= margin {
                self.in_use.push(hop.link);
            }
        }
    }

    /// The packets of a flow take the same hop as long as the hops in use stay the same. Look up
    /// `hops` anew for each packet.
    fn hop(&mut self, hops: &[Route<Link, (u32, u32)>], flow: usize) -> Option<Link> {
        self.update(hops);
        self.in_use.get(flow % self.in_use.len().max(1)).copied()
    }
}

fn main() {
    let policy = Steady {
        costs: BTreeMap::from([(1, 10), (2, 12), (3, 30)]),
        gain: 5,
    };
    let limits = Limits {
        destinations: 10,
        request_forwards: 10,
    };
    let mut router = Router::new("here", 0, policy, limits);
    for link in [1, 2, 3] {
        router.add_link(link);
        // Three neighbours are all 5 away from the destination.
        let distance = Some(Distance {
            sequence: 0,
            cost: (5, 1),
        });
        router.receive_update(
            &link,
            Update {
                destination: "there",
                distance,
            },
            u64::MAX,
        );
    }

    let mut spread = Spread {
        margin: 3,
        keep: 8,
        in_use: Vec::new(),
    };
    for cost in [10, 14, 17, 19, 25, 17] {
        router.policy_mut().costs.insert(1, cost);
        router.reevaluate();
        let selected = router.selected(&"there").unwrap();
        let hops = router.next_hops(&"there");
        let flows: Vec<Link> = (0..4).filter_map(|flow| spread.hop(hops, flow)).collect();
        println!(
            "Link 1 costs {cost}: advertised is link {} at {}, four flows take links {flows:?}",
            selected.link, selected.cost.0
        );
    }
}
