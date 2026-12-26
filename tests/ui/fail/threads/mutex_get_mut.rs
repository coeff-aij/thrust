//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

// What is written through `get_mut` is not checked, so nothing is known of the value after it.
fn main() {
    let mut count: Mutex<i64> = Mutex::new(1);
    let value = count.get_mut().unwrap();
    assert!(*value == 1);
    *value = -1;
    let seen = *count.lock().unwrap();
    assert!(seen == 1);
}
