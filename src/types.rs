//! What a router exchanges with its neighbours and its caller.
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {

/// How good a route is. A newer sequence number wins. At the same number the lower cost wins.
/// Only the destination raises its number.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Distance<Cost> {
    pub sequence: u64,
    pub cost: Cost,
}

/// A way to a destination over one link.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Route<Link, Cost> {
    pub link: Link,
    /// The sequence number in the neighbour's update.
    pub sequence: u64,
    /// The neighbour's own cost to the destination.
    pub reported: Cost,
    /// The whole cost, with this link added by [`Policy::extend`](crate::Policy::extend).
    pub cost: Cost,
}

/// A router tells its neighbours how far it is from a destination. `None` withdraws the route.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Update<Node, Cost> {
    pub destination: Node,
    pub distance: Option<Distance<Cost>>,
}

/// A router has a report that would be good to use, but it is not surely free of loops, because
/// the router once advertised a better distance. It asks for a route with at least this
/// sequence number.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Request<Node> {
    pub destination: Node,
    pub sequence: u64,
    /// How many routers may still pass the request on, the one that receives it included.
    pub forwards: u32,
}

/// A request and the one link to send it over.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct OutgoingRequest<Node, Link> {
    pub link: Link,
    pub request: Request<Node>,
}

/// What [`Router::advertise`](crate::Router::advertise) wants to have sent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Advertisement<Node, Link, Cost> {
    /// Send each of them over every link.
    pub updates: Vec<Update<Node, Cost>>,
    /// Send each of them over its own link.
    pub requests: Vec<OutgoingRequest<Node, Link>>,
}

/// Limits that hold for the whole life of a router.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Limits {
    /// How many destinations besides itself a router remembers. Updates about others are
    /// ignored. A destination that was ever advertised keeps its place for as long as the router
    /// lives. If `n` node names appear in that time, `n - 1` is enough.
    pub destinations: usize,
    /// [`Request::forwards`] of the requests that this router starts: how many routers may lie on
    /// the way to the destination. In a network of `n` routers, `n - 2` is enough. A router whose
    /// route is new enough already stops the request.
    pub request_forwards: u32,
}

} // verus!
