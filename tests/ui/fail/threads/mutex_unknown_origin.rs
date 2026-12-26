//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

// A contract that says nothing of the mutex: it may hold any value, and may be given any.
#[thrust::callable]
fn reset(count: &Mutex<i64>) -> i64 {
    let mut count = count.lock().unwrap();
    let old = *count;
    assert!(old >= 0);
    *count = 0;
    old
}

fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    let _old = reset(&count);
}
