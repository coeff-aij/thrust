//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;
use thrust_models::Model;
use thrust_threads::lock_invariant;

struct Slot<T> {
    value: Mutex<T>,
}

impl<T: Model> Model for Slot<T> {
    type Ty = Self;
}

// What a function writes to a mutex of a type parameter has to satisfy an invariant only its
// caller knows, so its contract requires it.
#[thrust_macros::requires(lock_invariant::<T>((*slot).value, value))]
#[thrust_macros::ensures(true)]
fn store<T: Model>(slot: &Slot<T>, value: T) {
    *slot.value.lock().unwrap() = value;
}

fn main() {
    let slot = Slot { value: Mutex::new(1_i64) };
    store(&slot, -1);
    assert!(*slot.value.lock().unwrap() > 0);
}
