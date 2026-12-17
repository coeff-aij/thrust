// Creusot's `examples/iterators/common.rs` (3620de437) in Thrust syntax: the iterator
// specification every case of the benchmark shares, used as Creusot's cases use it
// (`mod common; use common::Iterator;`). The ui harness does not run files under `auxiliary/`.
// `invariant`, and `next`'s `requires`/`ensures` of it, stand for Creusot's implicit type
// invariants of the iterator.
use thrust_macros::{ensures, law, predicate, requires};
use crate::thrust_models::forall;
use crate::thrust_models::model::Seq;
use crate::thrust_models::Model;

pub trait Iterator: Model {
    type Item: Model;

    #[predicate]
    fn produces(self, visited: Seq<<Self::Item as Model>::Ty>, o: Self) -> bool;

    #[predicate]
    fn completed(&mut self) -> bool;

    #[law]
    #[ensures(Self::produces(*a, Seq::empty(), *a))]
    fn produces_refl(a: &Self) {}

    #[law]
    #[requires(Self::produces(*a, ab, *b))]
    #[requires(Self::produces(*b, bc, *c))]
    #[ensures(Self::produces(*a, ab.concat(bc), *c))]
    fn produces_trans(a: &Self, ab: Seq<<Self::Item as Model>::Ty>, b: &Self, bc: Seq<<Self::Item as Model>::Ty>, c: &Self) {}

    #[predicate]
    fn invariant(self) -> bool {
        true
    }

    #[requires(Self::invariant(*self))]
    #[ensures(Self::invariant(!self))]
    #[ensures(result == None ==> Self::completed(self))]
    #[ensures(forall(|i| result == Some(i) ==> Self::produces(*self, Seq::singleton(i), !self)))]
    fn next(&mut self) -> Option<Self::Item>;
}
