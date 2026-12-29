//! Distances are in a total order.
use core::cmp::Ordering;
use root::model::*;
use root::Distance;
use vstd::laws_cmp::*;
use vstd::laws_eq::*;
use vstd::prelude::*;
use vstd::std_specs::cmp::{OrdSpec, PartialEqSpec, PartialOrdSpec};

verus! {

/// `a` is at least as good as `b`.
pub(crate) open spec fn covers<C: Ord>(a: Option<Distance<C>>, b: Distance<C>) -> bool {
    a matches Some(a) && !better(b, a)
}

/// What `obeys_cmp` means for `less`.
pub(crate) proof fn total_order<C: Ord>()
    requires
        obeys_cmp::<C>(),
    ensures
        forall|a: C| !#[trigger] less(a, a),
        forall|a: C, b: C, c: C| #[trigger] less(a, b) && #[trigger] less(b, c) ==> less(a, c),
        forall|a: C, b: C, c: C|
            #[trigger] less(a, c) && !#[trigger] less(a, b) ==> less(b, c),
{
    reveal(obeys_eq_spec_properties);
    reveal(obeys_partial_cmp_spec_properties);
    reveal(obeys_cmp_partial_ord);
    reveal(obeys_cmp_ord);
    assert forall|a: C, b: C| #![trigger a.cmp_spec(&b)]
        a.partial_cmp_spec(&b) == Some(a.cmp_spec(&b)) by {}
    assert forall|a: C, b: C, c: C| #[trigger] less(a, c) && !#[trigger] less(a, b)
        implies less(b, c) by {
        assert(b.partial_cmp_spec(&c) == Some(b.cmp_spec(&c)));
        assert(c.partial_cmp_spec(&b) == Some(c.cmp_spec(&b)));
        assert(b.partial_cmp_spec(&a) == Some(b.cmp_spec(&a)));
        assert(a.partial_cmp_spec(&b) == Some(a.cmp_spec(&b)));
        assert(c.partial_cmp_spec(&a) == Some(c.cmp_spec(&a)));
        if b.cmp_spec(&c) == Ordering::Equal {
            assert(b.eq_spec(&c));
            if a.cmp_spec(&b) == Ordering::Equal {
                assert(a.eq_spec(&c));
            }
        }
        if b.cmp_spec(&c) == Ordering::Greater {
            assert(c.cmp_spec(&b) == Ordering::Less);
            assert(a.cmp_spec(&b) == Ordering::Less);
        }
    }
}

/// `better` is a strict order in which any two distances can be compared, up to equal costs.
pub(crate) proof fn distance_order<C: Ord>()
    requires
        obeys_cmp::<C>(),
    ensures
        forall|a: Distance<C>| !#[trigger] better(a, a),
        forall|a: Distance<C>, b: Distance<C>, c: Distance<C>|
            #[trigger] better(a, b) && #[trigger] better(b, c) ==> better(a, c),
        forall|a: Distance<C>, b: Distance<C>, c: Distance<C>|
            #[trigger] better(a, c) && !#[trigger] better(a, b) ==> better(b, c),
{
    total_order::<C>();
}

} // verus!
