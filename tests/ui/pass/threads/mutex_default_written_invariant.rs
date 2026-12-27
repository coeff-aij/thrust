//@check-pass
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

impl LockInvariant for Count {
    #[thrust_macros::predicate]
    fn lock_invariant(self) -> bool {
        self.value >= 0
    }
}

// `Mutex::new` in verified code proves the invariant.
fn main() {
    let count: Mutex<Count> = Mutex::new(Count { value: 0 });
    assert!(count.lock().unwrap().value >= 0);
}
