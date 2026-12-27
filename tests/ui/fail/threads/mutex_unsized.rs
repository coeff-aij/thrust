//@no-rustfix
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

// The payload changes its type by a coercion, and the mutex keeps the invariant of the array.
fn main() { //~ ERROR: a `Mutex` of the unsized type `[i64]` is not supported
    let pair: Mutex<[i64; 2]> = Mutex::new([-1, -1]);
    let slot: &Mutex<[i64]> = &pair;
    assert!(slot.lock().unwrap()[0] > 0);
}
