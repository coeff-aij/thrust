//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_VERIFY_ONLY=main THRUST_THREADS=1

use std::sync::Mutex;

// Not selected, but analyzed: what it leaves in the mutex is part of the inferred invariant.
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn store(slot: &Mutex<i64>) {
    *slot.lock().unwrap() = -2;
}

fn main() {
    let slot: Mutex<i64> = Mutex::new(1);
    store(&slot);
    assert!(*slot.lock().unwrap() > 0);
}
