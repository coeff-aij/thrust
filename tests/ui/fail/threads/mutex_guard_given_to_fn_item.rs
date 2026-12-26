//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::{Mutex, MutexGuard};
use thrust_models::Model;

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn eat<T: Model>(_value: T) {}

#[thrust_macros::requires(thrust_macros::pre!(f(guard)))]
#[thrust_macros::ensures(true)]
fn run<'a, F: FnOnce(MutexGuard<'a, i64>)>(f: F, guard: MutexGuard<'a, i64>) {
    f(guard)
}

// `eat` requires the invariant wherever it is called from.
fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    let mut guard = count.lock().unwrap();
    *guard = -1;
    run(eat, guard);
    assert!(*count.lock().unwrap() > 0);
}
