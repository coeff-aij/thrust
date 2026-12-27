//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

// `forget` ends the borrow of the mutex, after which `into_inner` gives what the guard left.
fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    let mut guard = count.lock().unwrap();
    *guard = -2;
    std::mem::forget(guard);
    assert!(count.into_inner().unwrap() > 0);
}
