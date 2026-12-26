//@no-rustfix
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;
use thrust_models::Model;

#[derive(Default)]
struct Count {
    value: i64,
}

impl Model for Count {
    type Ty = Self;
}

impl LockInvariant for Count {
    #[thrust_macros::predicate]
    fn lock_invariant(self) -> bool {
        self.value > 0
    }
}

// std makes the mutex, and nothing proves the invariant of `Count::default()`.
fn main() { //~ ERROR: whose `LockInvariant` nothing proves
    let count: Mutex<Count> = Default::default();
    assert!(count.lock().unwrap().value > 0);
}
