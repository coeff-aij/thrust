//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A `for` over a local type implementing `Iterator` and `IteratorSpec`, whose invariant names
// `produced`.
use thrust_macros::{ensures, predicate, requires};
use thrust_models::implies;
use thrust_models::{FnParam, forall, Model};
use thrust_models::model::{Int, Seq};
use thrust_models::Ghost;

#[derive(PartialEq)]
struct Counter {
    cur: i64,
    end: i64,
}

impl Model for Counter {
    type Ty = Self;
}

impl Iterator for Counter {
    type Item = i64;

    fn next(&mut self) -> Option<i64> {
        if self.cur < self.end {
            let x = self.cur;
            self.cur += 1;
            Some(x)
        } else {
            None
        }
    }
}

impl IteratorSpec for Counter {
    #[predicate]
    fn inv(self) -> bool {
        self.cur <= self.end
    }

    #[predicate]
    fn produces(self, visited: Vec<i64>, o: Self) -> bool {
        self.end == o.end
        && self.cur <= o.cur && o.cur <= o.end
        && visited.len() == o.cur - self.cur
        && forall(|i: Int| implies(0 <= i && i < visited.len(), visited[i] == self.cur + i))
    }

    #[predicate]
    fn completed(&mut self) -> bool {
        (*self).cur >= (*self).end && *self == !self
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(
        a: &Self,
        ab: Seq<<Self::Item as Model>::Ty>,
        b: &Self,
        bc: Seq<<Self::Item as Model>::Ty>,
        c: &Self,
    ) {
    }
}

#[requires(n >= 0)]
#[ensures(2 * result == n * (n - 1))]
fn sum(n: i64) -> i64 {
    let mut s = 0;
    for x in (Counter { cur: 0, end: n }) {
        thrust_macros::invariant!(|
            iter: Counter,
            iter_old: Ghost<Counter>,
            produced: Ghost<Seq<Int>>,
            s: i64,
            n: FnParam<i64>
        |
            0 <= n.at_entry()
            && iter_old.cur == 0
            && iter_old.end == n.at_entry()
            && 2 * s == produced.len() * (produced.len() - 1));
        s += x;
    }
    s
}

fn main() {
    assert!(sum(4) == 6);
}
