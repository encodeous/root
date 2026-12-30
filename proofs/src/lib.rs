//! Proofs about networks of [`root::Router`], for users of
//! [Verus](https://github.com/verus-lang/verus). Nothing here runs, and the items show only under
//! Verus:
//!
//! - `loop_free::loop_free`: no path along next hops returns to its start, at any moment.
//! - `recovery::withdrawal`: a router cut off from a destination soon has no hop for it.
//! - `recovery::recovery`: packets from a router with a usable path soon reach the destination.
//! - `loop_free::a_new_router_is_a_start`, `loop_free::a_call_is_an_action` and
//!   `recovery::a_call_is_a_turn`: the contracts of the running code are steps of these networks.
//! - `recovery::a_steady_policy_chooses_steadily`: what `recovery` needs of your own policy.
//! - `possible::rounds_can_happen`: the rounds that `recovery` counts are possible.
//!
//! The [README](https://github.com/encodeous/root/tree/main/proofs) lists all assumptions.
#![no_std]
#![forbid(unsafe_code)]
use root as _;

#[cfg(verus_keep_ghost)]
mod examples;
#[cfg(verus_keep_ghost)]
pub mod loop_free;
#[cfg(verus_keep_ghost)]
pub mod network;
#[cfg(verus_keep_ghost)]
mod order;
#[cfg(verus_keep_ghost)]
pub mod possible;
#[cfg(verus_keep_ghost)]
pub mod recovery;
#[cfg(verus_keep_ghost)]
mod repair;
#[cfg(verus_keep_ghost)]
mod rounds;
#[cfg(verus_keep_ghost)]
mod settling;
