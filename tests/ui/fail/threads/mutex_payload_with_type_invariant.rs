//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;
use thrust_models::Model;

struct Count {
    value: i64,
}

impl Model for Count {
    type Ty = Self;
}

impl Invariant for Count {
    #[thrust_macros::predicate]
    fn invariant(self) -> bool {
        self.value > 0
    }
}

// Requires and ensures the type invariant.
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn double(count: &mut Count) {
    count.value = count.value * 2;
}

// The invariant inferred for the mutex carries the type invariant from one lock to the next.
fn main() {
    let count = Mutex::new(Count { value: 1 });
    count.lock().unwrap().value = 0;
    double(&mut count.lock().unwrap());
    assert!(count.lock().unwrap().value > 0);
}
