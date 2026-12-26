//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::Closure, Model};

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

// `main` runs it at a closure of its own, `run_generic` at one that Thrust does not analyze, which
// needs the check over `F` as well.
#[requires(forall(|f: Closure<F>, x: i64| thrust_macros::pre!(f(x))))]
#[ensures(true)]
fn in_generic<F: FnMut(i64)>(count: &Mutex<i64>, mut f: F) {
    f(1);
    let guard = count.lock().unwrap();
    drop_result(guard, |mut guard| {
        *guard = -1;
        guard
    });
}

fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    let other: Mutex<i64> = Mutex::new(1);
    run_generic(&1i64, &count);
    in_generic(&other, |_: i64| ());
    assert!(*count.lock().unwrap() > 0);
}
