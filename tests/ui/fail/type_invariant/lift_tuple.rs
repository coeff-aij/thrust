//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_models::Model;
// A tuple's invariant is its elements': the caller passes an element that breaks `Even`'s.
struct Even(i64);

impl Model for Even {
    type Ty = Self;
}

#[thrust_macros::context]
impl Invariant for Even {
    #[thrust_macros::predicate]
    fn invariant(self) -> bool {
        self.0 % 2 == 0
    }
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result % 2 == 0)]
fn first(p: (Even, u32)) -> i64 {
    p.0 .0
}

fn main() {
    first((Even(1), 7));
}
