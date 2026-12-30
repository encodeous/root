//! What the caller decides.
use crate::Route;
use vstd::prelude::*;

verus! {

/// The caller's types and choices. One policy serves one [`Router`](crate::Router).
///
/// A policy can make routes long, expensive or useless, but it can't cause a loop. The router
/// checks every answer: it leaves out a route whose cost did not grow, and takes a wrong index
/// for `None`.
///
/// `Ord`, `Eq` and `Clone` of the three types have to keep their usual promises: orders are
/// total, equal means the same, and a clone equals its original. Numbers, and tuples of
/// them, do. All routers of a network have to order costs the same way, and no value may change
/// later, for example through a `Cell`.
///
/// For routes to recover from changes, a policy also has to
///
/// - select a route whenever there is one, and never switch to a more expensive one,
/// - never make a more expensive route of a cheaper report over the same link,
/// - have a cost for every route that a neighbour may choose, not only for the cheapest.
///
/// If a method panics, drop the router and make a new one, as after a restart.
pub trait Policy {
    /// Names a destination, in the whole network.
    type Node: Ord + Clone;

    /// Names a link of this router. The other end may use another name.
    ///
    /// A name stands for one connection to one neighbour. It needs a new one at both ends when it
    /// leads elsewhere or either end starts again.
    type Link: Eq + Clone;

    /// Lower is better. It can be a number, or a tuple such as `(cost, hops)`.
    type Cost: Ord + Clone;

    /// The cost at the destination itself. The router asks once, when it is made.
    fn zero(&self) -> Self::Cost;

    /// The cost of a neighbour's route once this link is added. It has to be higher than
    /// `cost`. `None`: the route is not usable over this link, for example because the sum
    /// would overflow.
    fn extend(&self, link: &Self::Link, cost: &Self::Cost) -> Option<Self::Cost>;

    /// Chooses the route to advertise, as an index into `routes`. `None`: offer nothing.
    /// Neighbours may still send packets here until they have heard of it.
    ///
    /// `current` is the index of the route over the link that was selected before, if there is
    /// one. To avoid switching too often, return it unless another one is clearly better.
    ///
    /// The router calls this whenever something about the destination may have changed. `routes`
    /// has no duplicates and can be empty.
    fn select(
        &mut self,
        destination: &Self::Node,
        current: Option<usize>,
        routes: &[Route<Self::Link, Self::Cost>],
    ) -> Option<usize>;
}

} // verus!
