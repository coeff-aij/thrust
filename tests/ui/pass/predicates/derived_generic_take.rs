//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=120 THRUST_PER_INSTANCE_GENERICS=1
// slow: 36 s; derived predicates by default: pass/predicates/derived_take.rs, pass/predicates/derived_generic_law_instance.rs, fail/predicates/derived_generic_take_value.rs
// `creusot/take` with `produces` declared derived and left out of both `Range` and the generic
// `Take<I>`, each instance analyzed (`THRUST_PER_INSTANCE_GENERICS=1`): `Take<Range>` gets an
// unknown of its own, constrained by `Take::next` and the inherited laws checked at that instance.
// `main` asserts the first item.
use thrust_macros::{ensures, law, predicate, requires};
use thrust_models::forall;
use thrust_models::model::{Mut, Seq};
use thrust_models::Model;

// The generic `Take` is used at a call site: after `take(1)` the second `next` is `None`.

// Creusot's `common.rs`, the iterator specification every case shares: the trait predicates
// `produces(self, visited, o)`, `completed` and `invariant` (`true` unless the impl says otherwise),
// the laws `produces_refl` and `produces_trans` in Creusot's concatenation form, which every impl
// inherits and Thrust checks at each impl (Creusot restates them per impl with empty bodies), and
// `next` with Creusot's contract.
trait Iterator
where
    Self: Model,
    Self::Item: Model,
{
    type Item;

    #[predicate(derived)]
    fn produces(self, visited: Seq<<Self::Item as Model>::Ty>, o: Self) -> bool;

    #[predicate]
    fn completed(&mut self) -> bool;

    #[law]
    #[requires(Self::invariant(*a))]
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

pub struct Take<I> {
    iter: I,
    n: usize,
}

impl<I: Model> Model for Take<I> {
    type Ty = Take<<I as Model>::Ty>;
}

impl<I> Iterator for Take<I>
where
    I: Iterator + Model,
    <I as Iterator>::Item: Model,
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
    <<I as Iterator>::Item as Model>::Ty: Model<Ty = <<I as Iterator>::Item as Model>::Ty>,
    <Take<I> as Model>::Ty: Model<Ty = <Take<I> as Model>::Ty>,
{
    type Item = I::Item;

    fn next(&mut self) -> Option<I::Item> {
        if self.n != 0 {
            self.n -= 1;
            self.iter.next()
        } else {
            None
        }
    }

    #[predicate]
    fn invariant(self) -> bool {
        I::invariant(self.iter)
    }

    #[predicate]
    fn completed(&mut self) -> bool {
        ((*self).n == 0 && (*self).iter == (!self).iter && (*self).n == (!self).n)
        || ((*self).n > 0
            && (*self).n == (!self).n + 1
            && I::completed(Mut::new((*self).iter, (!self).iter)))
    }
}

#[derive(PartialEq)]
struct Range {
    start: isize,
    end: isize,
}

impl Model for Range {
    type Ty = Range;
}

impl Iterator for Range {
    type Item = isize;

    fn next(&mut self) -> Option<Self::Item> {
        if self.start < self.end {
            let item = self.start;
            self.start += 1;
            Some(item)
        } else {
            None
        }
    }

    #[predicate]
    fn completed(&mut self) -> bool {
        *self == !self && (*self).start >= (*self).end
    }
}

fn main() {
    let mut t = Take {
        iter: Range { start: 0, end: 10 },
        n: 1,
    };
    let first = t.next();
    let second = t.next();
    assert!(matches!(first, Some(0)));
    assert!(matches!(second, None));
}
