//! What the verification of the code needs to know about lists, copies and orders.
use crate::model::*;
use crate::{Distance, Policy, Request, Route};
use vstd::laws_cmp::*;
use vstd::pervasive::{cloned, obeys_clone_eq};
use vstd::prelude::*;
use vstd::std_specs::cmp::{OrdSpec, PartialOrdSpec};

verus! {

/// A list of pairs, read as a map.
pub open spec fn by_key<K, V>(items: Seq<(K, V)>) -> Map<K, V>
    decreases items.len(),
{
    if items.len() == 0 {
        Map::empty()
    } else {
        by_key(items.drop_last()).insert(items.last().0, items.last().1)
    }
}

/// No key is there twice.
pub open spec fn distinct<K, V>(items: Seq<(K, V)>) -> bool
    decreases items.len(),
{
    items.len() == 0 || (distinct(items.drop_last()) && !by_key(items.drop_last()).contains_key(
        items.last().0,
    ))
}

pub broadcast proof fn by_key_push<K, V>(items: Seq<(K, V)>, item: (K, V))
    ensures
        #![trigger items.push(item)]
        by_key(items.push(item)) == by_key(items).insert(item.0, item.1),
        distinct(items.push(item)) <==> distinct(items) && !by_key(items).contains_key(item.0),
{
    assert(items.push(item).drop_last() =~= items);
}

/// One step through a list.
pub proof fn next_item<K, V>(items: Seq<(K, V)>, i: int)
    requires
        0 <= i < items.len(),
        distinct(items),
    ensures
        items.take(i + 1) == items.take(i).push(items[i]),
        distinct(items.take(i + 1)),
    decreases items.len(),
{
    assert(items.take(i + 1) =~= items.take(i).push(items[i]));
    if i + 1 < items.len() {
        next_item(items.drop_last(), i);
        assert(items.drop_last().take(i + 1) =~= items.take(i + 1));
    } else {
        assert(items.take(i + 1) =~= items);
    }
}

pub broadcast proof fn no_duplicates_push<T>(items: Seq<T>, item: T)
    requires
        items.no_duplicates(),
        !items.contains(item),
    ensures
        #[trigger] items.push(item).no_duplicates(),
{
}

/// The first item that is kept.
pub proof fn first_kept<T>(items: Seq<T>, keep: spec_fn(T) -> bool, i: int)
    requires
        0 <= i <= items.len(),
        forall|j: int| 0 <= j < i ==> !keep(#[trigger] items[j]),
        i < items.len() ==> keep(items[i]),
    ensures
        items.filter(keep).len() > 0 <==> i < items.len(),
        i < items.len() ==> items.filter(keep)[0] == items[i],
    decreases items.len(),
{
    reveal(Seq::filter);
    if items.len() > 0 {
        let n = items.len() - 1;
        first_kept(items.drop_last(), keep, if i < n { i } else { n });
    }
}

/// What is made of the caller's types can be copied as well.
pub proof fn copies_are_equal<P: Policy>()
    requires
        lawful_types::<P>(),
    ensures
        obeys_clone_eq::<Distance<P::Cost>>(),
        obeys_clone_eq::<Request<P::Node>>(),
        obeys_clone_eq::<Route<P::Link, P::Cost>>(),
{
    assert forall|a: Distance<P::Cost>, b: Distance<P::Cost>| #[trigger]
        cloned(a, b) implies a == b by {
        assert(cloned(a.cost, b.cost));
    }
    assert forall|a: Request<P::Node>, b: Request<P::Node>| #[trigger]
        cloned(a, b) implies a == b by {
        assert(cloned(a.destination, b.destination));
    }
    assert forall|a: Route<P::Link, P::Cost>, b: Route<P::Link, P::Cost>| #[trigger]
        cloned(a, b) implies a == b by {
        assert(cloned(a.link, b.link) && cloned(a.reported, b.reported) && cloned(a.cost, b.cost));
    }
}

pub proof fn better_is_transitive<C: Ord>()
    requires
        obeys_cmp::<C>(),
    ensures
        forall|a: Distance<C>, b: Distance<C>, c: Distance<C>|
            #[trigger] better(a, b) && #[trigger] better(b, c) ==> better(a, c),
{
    reveal(obeys_partial_cmp_spec_properties);
    reveal(obeys_cmp_ord);
    assert forall|a: C, b: C, c: C| #[trigger] less(a, b) && #[trigger] less(b, c) implies less(a, c) by {
        assert(b.partial_cmp_spec(&c) == Some(b.cmp_spec(&c)));
        assert(a.partial_cmp_spec(&c) == Some(a.cmp_spec(&c)));
    }
}

} // verus!
