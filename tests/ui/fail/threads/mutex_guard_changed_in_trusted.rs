//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;
use thrust_models::model::Mut;
use thrust_models::Model;

#[thrust::trusted]
#[thrust_macros::requires(thrust_models::forall(|value: Mut<<T as Model>::Ty>|
    thrust_macros::pre!(f(value))))]
#[thrust_macros::ensures(true)]
fn with<T: Model, F: FnOnce(&mut T)>(mut value: T, f: F) {
    f(&mut value)
}

// Nothing shows that `with` drops the guard, so the closure has to keep the invariant.
fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    with(count.lock().unwrap(), |guard| **guard = -1);
    assert!(*count.lock().unwrap() > 0);
}
