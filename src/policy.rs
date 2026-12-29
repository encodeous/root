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
/// them, do.
pub trait Policy {
    /// Names a destination, in the whole network.
    type Node: Ord + Clone;

    /// Names a link of this router. The other end may use another name.
    ///
    /// A name stands for one link between two routers. When either of them starts again, the
    /// link needs a new name at both ends, see [`Router::new`](crate::Router::new).
    type Link: Eq + Clone;

    /// Lower is better. It can be a number, or a tuple such as `(cost, hops)`.
    type Cost: Ord + Clone;

    /// The cost at the destination itself. The router asks once, when it is made.
    fn zero(&self) -> Self::Cost;

    /// The cost of a neighbour's route once this link is added. It has to be higher than
    /// `cost`. `None`: the route is not usable over this link, for example because the sum
    /// would overflow.
    fn extend(&self, link: &Self::Link, cost: &Self::Cost) -> Option<Self::Cost>;

    /// Chooses the route to advertise, as an index into `routes`. `None`: advertise nothing,
    /// so that no neighbour sends packets for this destination here.
    ///
    /// `current` is the index of the route that was selected before, if it is still there. To
    /// avoid switching too often, return it unless another one is clearly better.
    ///
    /// The router calls this whenever something about the destination has changed. `routes`
    /// can be empty.
    fn select(
        &mut self,
        destination: &Self::Node,
        current: Option<usize>,
        routes: &[Route<Self::Link, Self::Cost>],
    ) -> Option<usize>;
}

} // verus!
