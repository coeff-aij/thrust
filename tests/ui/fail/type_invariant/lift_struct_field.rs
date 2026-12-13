//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_models::Model;
// A struct whose model is itself has the invariants of its fields: the caller passes a field that
// breaks `Even`'s.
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

struct Pair {
    e: Even,
    n: u32,
}

impl Model for Pair {
    type Ty = Self;
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result % 2 == 0)]
fn get(p: &Pair) -> i64 {
    p.e.0
}

fn main() {
    get(&Pair { e: Even(3), n: 3 });
}
