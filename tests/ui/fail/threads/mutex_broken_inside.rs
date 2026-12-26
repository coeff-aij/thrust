//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

// The value is odd when the guard is dropped.
fn main() {
    let even: Mutex<i64> = Mutex::new(0);
    {
        let mut value = even.lock().unwrap();
        *value += 1;
    }
    let value = even.into_inner().unwrap();
    assert!(value % 2 == 0);
}
