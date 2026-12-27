//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

// The closure borrows the guard, and its body has the effects on what it guards.
fn main() {
    let sum: Mutex<i64> = Mutex::new(0);
    {
        let mut guard = sum.lock().unwrap();
        let mut add = |x: i64| *guard += x;
        add(1);
        add(-2);
    }
    let sum = sum.into_inner().unwrap();
    assert!(sum >= 0);
}
