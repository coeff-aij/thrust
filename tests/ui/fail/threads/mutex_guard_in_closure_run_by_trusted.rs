//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

use thrust_macros::{ensures, requires};

#[requires(thrust_macros::pre!(f(-1)))]
#[ensures(true)]
fn apply<F: FnMut(i64)>(mut f: F) {
    f(-1)
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn run_generic(count: &Mutex<i64>) {
    in_generic(count, 1u8)
}

// Only the trusted `run_generic` runs it, but its body is verified code: the closure in it, which
// owns the guard, is checked over `T`.
#[requires(true)]
#[ensures(true)]
fn in_generic<T>(count: &Mutex<i64>, _value: T) {
    let mut guard = count.lock().unwrap();
    apply(move |x: i64| *guard = x)
}

fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    run_generic(&count);
    assert!(*count.lock().unwrap() > 0);
}
