//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;
use thrust_models::Model;

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(!slot.0 == None)]
fn clear<T: Model>(slot: (&mut Option<T>, i64)) {
    *slot.0 = None;
}

// The contract of `clear` does not say that it releases a guard, so its call requires the
// invariant.
fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    let mut guard = count.lock().unwrap();
    *guard = -1;
    let mut slot = Some(guard);
    clear((&mut slot, 0));
    drop(slot);
    assert!(*count.lock().unwrap() > 0);
}
