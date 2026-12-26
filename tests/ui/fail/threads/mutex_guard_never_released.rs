//@no-rustfix
//@compile-flags: -C debug-assertions=off -C opt-level=3
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1 THRUST_OPTIMIZED_MIR=1

use std::sync::Mutex;

// The optimized MIR moves the guard field by field, which its model does not have.
fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    let mut guard = count.lock().unwrap();
    *guard = -1;
    let held = Some(guard);
    match held {
        None => {}
        Some(_guard) => loop {}, //~ ERROR: a `MutexGuard` is split into its fields here
    }
}
