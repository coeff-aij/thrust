//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    if let Ok(mut guard) = count.lock() {
        *guard = 2;
    }
    let count = *match count.lock() {
        Ok(guard) => guard,
        Err(poisoned) => poisoned.into_inner(),
    };
    assert!(1 <= count && count < 2);
}
