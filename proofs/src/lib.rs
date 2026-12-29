//! What follows for networks of routers of the crate [`root`]. Nothing here runs. These are proofs
//! about the contracts of [`root::Router`], for users of
//! [Verus](https://github.com/verus-lang/verus).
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
