//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

// The borrow ends when the mutex is dropped, not when a guard is.
fn main() {
    let mut x: i64 = 0;
    {
        let slot = Mutex::new(&mut x);
        **slot.lock().unwrap() = 1;
        **slot.lock().unwrap() = 2;
    }
    assert!(x == 0);
}
