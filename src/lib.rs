//! Loop-free, I/O-free distance-vector routing, after Babel (RFC 8966).
//!
//! A [`Router`] is one node of a network. For each destination it lists the next hops that it
//! knows to be free of routing loops. A [`Policy`] supplies the types, the cost function and the
//! choice of route. Encoding, transport and timing are up to the caller.
//!
//! ```
//! use root::{Limits, Policy, Route, Router};
//!
//! /// Every link costs 1, and the shortest path wins.
//! struct Shortest;
//!
//! impl Policy for Shortest {
//!     type Node = &'static str;
//!     type Link = u32;
//!     type Cost = u32;
//!
//!     fn zero(&self) -> u32 {
//!         0
//!     }
//!     fn extend(&self, _link: &u32, cost: &u32) -> Option<u32> {
//!         cost.checked_add(1)
//!     }
//!     fn select(
//!         &mut self,
//!         _destination: &&'static str,
//!         _current: Option<usize>,
//!         routes: &[Route<u32, u32>],
//!     ) -> Option<usize> {
//!         (0..routes.len()).min_by_key(|&i| routes[i].cost)
//!     }
//! }
//!
//! let limits = Limits { destinations: 100, request_forwards: 16 };
//! let mut alice = Router::new("alice", 0, Shortest, limits);
//! let mut bob = Router::new("bob", 0, Shortest, limits);
//! // One link between them. Alice calls her end 1, and Bob calls his 7.
//! alice.add_link(1);
//! bob.add_link(7);
//!
//! let (now, lifetime) = (1_000, 180);
//! for update in alice.advertise().updates {
//!     bob.receive_update(&7, update, now + lifetime);
//! }
//! assert_eq!(bob.next_hops(&"alice")[0].link, 7);
//!
//! // Alice falls silent.
//! assert_eq!(bob.next_expiry(), Some(1_180));
//! bob.expire(1_180);
//! assert!(bob.next_hops(&"alice").is_empty());
//! ```
//!
//! See [`Router`] for what the caller has to do to rule out loops, and [`Policy`] for what makes a
//! good policy.
#![no_std]
#![forbid(unsafe_code)]
// Proofs speak about the items of a list by their index.
#![allow(clippy::needless_range_loop)]

extern crate alloc;

mod destination;
#[cfg(verus_keep_ghost)]
mod lemmas;
#[cfg(verus_keep_ghost)]
pub mod model;
mod policy;
mod router;
mod types;

pub use policy::Policy;
pub use router::Router;
pub use types::*;

/// Keeps the policy in the README compiling.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct Readme;
