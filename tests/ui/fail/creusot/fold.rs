//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
use thrust_macros::{ensures, law, predicate, requires};
use thrust_models::implies;
use thrust_models::FnParam;
use thrust_models::forall;
use thrust_models::model::{Int, Seq};
use thrust_models::Model;

// A hand-written fold over `range.rs`'s Range: `acc` stays non-negative because the closure's
// contract keeps every result non-negative on non-negative inputs. No Creusot counterpart; an
// addition in the spirit of Creusot's examples.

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

// `fold` over a `Range`: the closure is defined on every `(a, x)` with `a >= 0` and `x` in
// `[start, end)`, and every result it returns on non-negative inputs is itself non-negative, so
// the accumulator stays non-negative throughout.
#[requires(0 <= start && start <= end && init >= 0)]
#[requires(forall(|a: isize|
    forall(|x: isize| (a >= 0 && start <= x && x < end) ==> thrust_macros::pre!(f(a, x)))))]
#[requires(forall(|a: isize|
    forall(|x: isize|
        forall(|r: isize| (a >= 0 && x >= 0) ==> (thrust_macros::post!(f(a, x), r) ==> r >= 0)))))]
#[ensures(result > 0)]
fn fold<F: Fn(isize, isize) -> isize>(start: isize, end: isize, init: isize, f: F) -> isize {
    let mut it = Range { start, end };
    let mut acc = init;
    while let Some(x) = it.next() {
        thrust_macros::invariant!(|it: Range, acc: isize, f: FnParam<F>|
            0 <= it.start && it.start <= it.end
            && acc >= 0
            && forall(|a: isize|
                forall(|x: isize|
                    (a >= 0 && it.start <= x && x < it.end)
                    ==> thrust_macros::pre!(f.at_entry()(a, x))))
            && forall(|a: isize|
                forall(|x: isize|
                    forall(|r: isize|
                        (a >= 0 && x >= 0)
                        ==> (thrust_macros::post!(f.at_entry()(a, x), r) ==> r >= 0)))));
        acc = f(acc, x);
    }
    acc
}

fn main() {}
