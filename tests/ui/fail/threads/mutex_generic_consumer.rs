//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

fn eat<T>(_value: T) {}

// `eat` releases the guard without knowing of it, so the invariant is required at its call.
fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    let mut guard = count.lock().unwrap();
    *guard = -2;
    eat(guard);
    let count = *count.lock().unwrap();
    assert!(count > 0);
}
