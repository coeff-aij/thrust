//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
use thrust_macros::{closure, ensures, law, predicate, requires};
use thrust_models::implies;
use thrust_models::{exists, forall};
use thrust_models::model::{Closure, Mut};
use thrust_models::model::{Int, Seq};
use thrust_models::Model;

// `find` generic in the iterator `I` and an `FnMut` predicate `P`, as std's `Iterator::find` is
// (with the predicate taking the item by value, `I::Item: Copy`, where std passes `&I::Item`).
// No Creusot counterpart; `main` calls it at `Range` with a concrete closure.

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

    #[predicate]
    fn produces(self, visited: Seq<<Self::Item as Model>::Ty>, o: Self) -> bool {
        self.end == o.end
        && self.start <= o.start
        && implies(visited.len() > 0, o.start <= o.end)
        && visited.len() == o.start - self.start
        && forall(|i: Int| implies(0 <= i && i < visited.len(), visited[i] == self.start + i))
    }
}

// `find` over any iterator: the predicate may be called on every item in every state, and a
// returned item is one on which some call of it returned `true`.
#[requires(I::invariant(iter))]
#[requires(forall(|c: Closure<P>, x: <<I as Iterator>::Item as Model>::Ty|
    thrust_macros::pre!(c(x))))]
#[ensures(forall(|v: <<I as Iterator>::Item as Model>::Ty|
    result == Some(v)
    ==> exists(|c: Closure<P>, d: Closure<P>| thrust_macros::post!(Mut::new(c, d)(v), false))))]
fn find<I, P>(iter: I, mut p: P) -> Option<I::Item>
where
    I: Iterator + Model,
    P: FnMut(I::Item) -> bool,
    <I as Iterator>::Item: Model + Copy,
    <I as Model>::Ty: Model<Ty = <I as Model>::Ty>,
    <<I as Iterator>::Item as Model>::Ty: Model<Ty = <<I as Iterator>::Item as Model>::Ty>,
{
    let mut it = iter;
    while let Some(x) = it.next() {
        thrust_macros::invariant!(
            I::invariant(it)
            && forall(|c: Closure<P>, x: <<I as Iterator>::Item as Model>::Ty|
                thrust_macros::pre!(c(x)))
        );
        if p(x) {
            return Some(x);
        }
    }
    None
}

fn main() {
    let c = closure!(
        ensures(result == (x >= 5)),
        |x: isize| -> bool { x >= 5 },
    );
    let r = find(Range { start: 0, end: 10 }, c);
    assert!(match r { Some(v) => v >= 5, None => true });
}
