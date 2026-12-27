//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

// Of a mutex of any type, only that it gives a `T` that may be put back.
fn replace<T: Copy>(slot: &Mutex<T>, with: &Mutex<T>) -> T {
    let _with = with.lock().unwrap();
    let slot = slot.lock().unwrap();
    *slot
}

fn main() {
    let one: Mutex<i64> = Mutex::new(1);
    let two: Mutex<i64> = Mutex::new(2);
    let value = replace(&one, &two);
    assert!(value == 2);
}
