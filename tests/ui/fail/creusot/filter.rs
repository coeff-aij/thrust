//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=300
use thrust_macros::{ensures, invariant, law, predicate, requires};
use thrust_models::implies;
use thrust_models::FnParam;
use thrust_models::forall;
use thrust_models::model::{Int, Seq};
use thrust_models::Model;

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

// `filter`: collects every item of a Range at or above `k`. Every collected item meets the
// bound, and the result is no longer than the range itself.
// No Creusot counterpart; an addition in the spirit of Creusot's examples.
#[requires(start <= end)]
#[ensures(
    forall(|j: Int| (0 <= j && j < result.len()) ==> result[j] > k) && result.len() <= end - start
)]
fn filter(start: isize, end: isize, k: isize) -> Vec<isize> {
    let mut it = Range { start, end };
    let mut out: Vec<isize> = Vec::new();
    while let Some(x) = it.next() {
        invariant!(|
            it: Range,
            out: Vec<isize>,
            start: FnParam<isize>,
            end: FnParam<isize>,
            k: isize
        |
            it.start >= start.at_entry() && it.start <= end.at_entry()
            && it.end == end.at_entry()
            && out.len() <= it.start - start.at_entry()
            && forall(|j: Int| (0 <= j && j < out.len()) ==> out[j] >= k));
        if x >= k {
            out.push(x);
        }
    }
    out
}

fn main() {}
