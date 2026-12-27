//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::{Mutex, MutexGuard};

use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[thrust::trusted]
#[requires(thrust_macros::pre!(f(value)))]
#[ensures(true)]
fn run_and_drop<T: Model, F: FnOnce(T) -> T>(value: T, f: F) {
    drop(f(value))
}

// Trusted code runs it with the precondition that the call in `main` proves.
fn write<T: Model>(mut guard: MutexGuard<'_, i64>) -> MutexGuard<'_, i64> {
    *guard = -1;
    guard
}

fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    run_and_drop(count.lock().unwrap(), write::<u8>);
    assert!(*count.lock().unwrap() > 0);
}
