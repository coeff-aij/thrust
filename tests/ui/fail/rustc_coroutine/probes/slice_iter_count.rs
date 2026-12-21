//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables -A unused_parens
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300 THRUST_TRY_SPECS=1

use thrust_macros::{ensures, law, predicate, requires};
use thrust_models::implies;
use thrust_models::{FnParam, Model};
use thrust_models::model::{Int, Mut, Seq, UInt};
use thrust_models::{exists, forall};
pub struct Wrapped<T> {
    raw: Vec<T>,
}

// The iterator trait, local to the case study (rewrites.md R9): Creusot's `common.rs` as the
// Creusot benchmark cases of the fork declare it (tests/ui/pass/creusot/range.rs), with the
// predicates `produces`, `completed` and `invariant` (`true` unless the impl says otherwise), the
// laws `produces_refl` and `produces_trans`, which every impl inherits and Thrust checks at each
// impl, and `next` with Creusot's contract. It shadows std's `Iterator`.
trait Iterator
where
    Self: Model,
    Self::Item: Model,
{
    type Item;

    #[predicate]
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
    fn produces_trans(
        a: &Self,
        ab: Seq<<Self::Item as Model>::Ty>,
        b: &Self,
        bc: Seq<<Self::Item as Model>::Ty>,
        c: &Self,
    ) {
    }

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

impl<T: Model> Model for Wrapped<T> {
    type Ty = <[T] as Model>::Ty;
}

impl<T> Wrapped<T> {
    #[thrust::trusted]
    #[requires(true)]
    #[ensures((!self).len() == (*self).len() + 1)]
    fn push(&mut self, value: T) {
        self.raw.push(value);
    }

    #[requires(true)]
    #[ensures(result == raw)]
    fn from_raw(raw: Vec<T>) -> Wrapped<T> {
        Wrapped { raw }
    }
}


// Rewrite (rewrites.md R8): `collect` with a verified body, in place of `Iterator::collect` into
// the collection: the collection is what the iterator produced before it completed.
#[requires(J::invariant(iter))]
#[ensures(exists(|visited: Seq<<T as Model>::Ty>, mid: <J as Model>::Ty, fin: <J as Model>::Ty|
    J::produces(iter, visited, mid) && J::completed(Mut::new(mid, fin)) && result == visited))]
fn collect_wrapped<T, J>(iter: J) -> Wrapped<T>
where
    T: Model,
    J: Iterator<Item = T>,
{
    let mut it = iter;
    J::produces_refl(&it);
    let mut v: Vec<T> = Vec::new();
    while let Some(x) = it.next() {
        thrust_macros::invariant!(|it: J, v: Vec<T>, iter: FnParam<J>|
            J::invariant(it) && J::produces(iter.at_entry(), v, it));
        v.push(x);
    }
    Wrapped::from_raw(v)
}

pub struct SliceIter<'a, T> {
    raw: &'a [T],
    pos: usize,
}

impl<'a, T: Model> Model for SliceIter<'a, T> {
    type Ty = (<&'a [T] as Model>::Ty, UInt);
}

impl<'a, T: Model> Iterator for SliceIter<'a, T>
{
    type Item = &'a T;

    fn next(&mut self) -> Option<&'a T> {
        self.next_item()
    }

    #[predicate]
    fn invariant(self) -> bool {
        self.1 <= self.0.len()
    }

    #[predicate]
    fn produces(self, visited: Seq<<Self::Item as Model>::Ty>, o: Self) -> bool {
        self.0 == o.0
        && self.1 <= o.1 && o.1 <= self.0.len()
        && visited.len() == o.1 - self.1
        && forall(|i: Int| implies(0 <= i && i < visited.len(), visited[i] == &self.0[self.1 + i]))
    }

    #[predicate]
    fn completed(&mut self) -> bool {
        (*self).1 >= (*self).0.len() && *self == !self
    }
}

// The trusted stub behind `next`: Thrust trusts a function only on its own contract, and the
// method of an impl of the local trait has the trait's.
impl<'a, T: Model> SliceIter<'a, T>
{
    #[thrust::trusted]
    #[requires(<Self as Iterator>::invariant(*self))]
    #[ensures(
        <Self as Iterator>::invariant(!self)
        && (result == None ==> <Self as Iterator>::completed(self))
        && forall(|x: <&'a T as Model>::Ty|
            result == Some(x) ==> <Self as Iterator>::produces(*self, Seq::singleton(x), !self))
    )]
    fn next_item(&mut self) -> Option<&'a T> {
        None
    }
}

fn iter_of(raw: &[u32]) -> SliceIter<'_, u32> {
    SliceIter { raw, pos: 0 }
}

#[requires(true)]
#[ensures(result.len() == (*xs).len() + 1)]
fn collect_all(xs: &[u32]) -> Wrapped<&u32> {
    collect_wrapped(iter_of(xs))
}

fn main() {}
