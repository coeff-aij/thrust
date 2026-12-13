//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_models::Model;
// An enum whose model is itself has the invariants of its payloads: the caller passes a `Two`
// whose `Even` breaks the invariant.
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

enum Slot {
    Empty,
    Full(Even),
    Two(u32, Even),
}

impl Model for Slot {
    type Ty = Self;
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(result % 2 == 0)]
fn value(s: Slot) -> i64 {
    match s {
        Slot::Empty => 0,
        Slot::Full(e) => e.0,
        Slot::Two(_, e) => e.0,
    }
}

fn main() {
    value(Slot::Empty);
    value(Slot::Full(Even(2)));
    value(Slot::Two(1, Even(5)));
}
