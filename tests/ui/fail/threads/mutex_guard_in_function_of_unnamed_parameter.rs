//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[thrust::trusted]
#[requires(thrust_macros::pre!(f(value)))]
#[ensures(true)]
fn run_and_drop<T: Model, F: FnOnce(T) -> T>(value: T, f: F) {
    drop(f(value))
}

// Neither the signature nor a bound names `T`, and there is no contract: the function has one type for
// all its calls, and is not analyzed at `u8`, where the trusted function runs it.
fn in_generic<T>(count: &Mutex<i64>) {
    let guard = count.lock().unwrap();
    run_and_drop(guard, |mut guard| { //~ ERROR: gives a `MutexGuard`, and has no contract to check it against
        *guard = -1;
        guard
    });
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn run_generic(count: &Mutex<i64>) {
    in_generic::<u8>(count)
}

fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    run_generic(&count);
    assert!(*count.lock().unwrap() > 0);
}
