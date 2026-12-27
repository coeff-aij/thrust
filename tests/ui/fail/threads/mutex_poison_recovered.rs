//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

// The guard is taken out of the error of a poisoned mutex, whose value keeps the invariant too.
fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    {
        let mut guard = count.lock().unwrap_or_else(|error| error.into_inner());
        *guard = -2;
    }
    assert!(*count.lock().unwrap_or_else(|error| error.into_inner()) > 0);
}
