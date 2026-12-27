//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;
use thrust_models::model::Int;
use thrust_threads::lock_invariant;

// A contract can say what the mutex it is given holds.
#[thrust_macros::requires(thrust_models::forall(|v: Int|
    lock_invariant::<i64>(*slot, v) ==> v > 0))]
#[thrust_macros::ensures(result > 0)]
fn get(slot: &Mutex<i64>) -> i64 {
    *slot.lock().unwrap()
}

fn main() {
    let slot: Mutex<i64> = Mutex::new(0);
    let value = get(&slot);
    assert!(value > 0);
}
