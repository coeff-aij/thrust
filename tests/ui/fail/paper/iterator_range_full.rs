//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables -A unused_parens -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The pass test of the same name with `Range::produces` off by one, so `next` does not produce its
// item.
use thrust_models::implies;
use thrust_macros::{ensures, law, predicate, requires};
use thrust_models::model::{Int, Seq};
use thrust_models::{forall, Model};

#[derive(PartialEq)]
struct Range { start: i64, end: i64 }
impl Model for Range { type Ty = Range; }

trait Iterator
where
    Self: Model,
    Self::Item: Model,
{
    type Item;
    #[requires(Self::invariant(*self))]
    #[ensures(Self::invariant(!self))]
    #[ensures(result == None ==> Self::completed(self))]
    #[ensures(forall(|i| result == Some(i) ==> Self::produces(*self, Seq::singleton(i), !self)))]
    fn next(&mut self) -> Option<Self::Item>;
    #[predicate] fn invariant(self) -> bool;
    #[predicate] fn completed(&mut self) -> bool;
    #[predicate] fn produces(self, visited: Seq<<Self::Item as Model>::Ty>, o: Self) -> bool;
    #[law]
    #[requires(Self::invariant(*a))]
    #[ensures(Self::produces(*a, Seq::empty(), *a))]
    fn produces_refl(a: &Self) {}
    #[law]
    #[requires(Self::produces(*a, s, *b))]
    #[requires(Self::produces(*b, t, *c))]
    #[ensures(Self::produces(*a, s.concat(t), *c))]
    fn produces_trans(a: &Self, s: Seq<<Self::Item as Model>::Ty>, b: &Self, t: Seq<<Self::Item as Model>::Ty>, c: &Self) {}
}

impl Iterator for Range {
    type Item = i64;
    fn next(&mut self) -> Option<i64> {
        if self.start < self.end { let item = self.start; self.start += 1; Some(item) }
        else { None }
    }
    #[predicate] fn invariant(self) -> bool {
        true
    }
    #[predicate] fn completed(&mut self) -> bool {
        *self == !self && self.start >= self.end
    }
    #[predicate] fn produces(self, v: Seq<Int>, o: Self) -> bool {
        self.end == o.end
        && self.start <= o.start
        && implies(v.len() > 0, o.start <= o.end)
        && v.len() == o.start - self.start
        && forall(|i: Int| implies(0 <= i && i < v.len(), v[i] == self.start + i + 1))
    }
}

fn main() {}
