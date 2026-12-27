//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::{Mutex, MutexGuard};
use thrust_models::Model;

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn eat<T: Model>(_value: T) {}

fn run<'a>(count: &'a Mutex<i64>) {
    let f: fn(MutexGuard<'a, i64>) = eat;
    let mut guard = count.lock().unwrap();
    *guard = -1;
    f(guard);
}

fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    run(&count);
    assert!(*count.lock().unwrap() > 0);
}
