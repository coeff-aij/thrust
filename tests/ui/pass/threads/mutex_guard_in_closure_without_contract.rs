//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn run_generic<T: Model>(_type: &T, count: &Mutex<i64>) {
    in_generic(count, |_: i64| ())
}

#[thrust::trusted]
#[requires(thrust_macros::pre!(f(value)))]
#[ensures(true)]
fn drop_result<T: Model, F: FnOnce(T) -> T>(value: T, f: F) {
    drop(f(value))
}

#[requires(true)]
#[ensures(true)]
fn in_generic<F: FnOnce(i64)>(count: &Mutex<i64>, f: F) {
    with_contract(count, f)
}

// With a written contract, the closure in it is checked over `F`.
#[requires(true)]
#[ensures(true)]
fn with_contract<F: FnOnce(i64)>(count: &Mutex<i64>, _f: F) {
    let guard = count.lock().unwrap();
    drop_result(guard, |mut guard| {
        *guard = 2;
        guard
    });
}

fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    run_generic(&1i64, &count);
    assert!(*count.lock().unwrap() > 0);
}
