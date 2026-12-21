//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `find` keeps `inv`, as each `next` it takes does. `produces` here does not bound the state it
// reaches, so that is where `c.cur <= c.end` comes from.
use thrust_macros::predicate;
use thrust_models::implies;
use thrust_models::{forall, Model, model::{Int, Seq}};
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
        && self.cur <= o.cur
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

fn main() {
    let mut c = Counter { cur: 0, end: 3 };
    let _ = c.find(
        #[thrust_macros::requires(true)]
        #[thrust_macros::ensures(result == (*x == 5))]
        |x: &i64| -> bool { *x == 5 });
    assert!(c.cur <= c.end);
}
