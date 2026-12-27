//@error-in-other-file: Unsat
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

// `write` is analyzed at `u8` for the call in `main` and for the one in `in_generic`, which only
// trusted code runs: the closure has a type for each.
fn write<T: Model>(count: &Mutex<i64>, value: i64, _tag: T) {
    let guard = count.lock().unwrap();
    run_and_drop(guard, move |mut guard| {
        *guard = value;
        guard
    });
}

#[requires(true)]
#[ensures(true)]
fn in_generic<T: Model>(count: &Mutex<i64>, tag: T) {
    write(count, -1, tag)
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn run_generic(count: &Mutex<i64>) {
    in_generic(count, 1u8)
}

fn main() {
    let other: Mutex<i64> = Mutex::new(1);
    write(&other, 2, 1u8);
    let count: Mutex<i64> = Mutex::new(1);
    run_generic(&count);
    assert!(*count.lock().unwrap() > 0);
}
