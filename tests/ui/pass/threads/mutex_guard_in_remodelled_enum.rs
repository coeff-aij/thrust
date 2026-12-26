//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::{Mutex, MutexGuard};
use thrust_models::Model;

enum Held<'a> {
    Yes(MutexGuard<'a, i64>),
    No,
}

impl<'a> Model for Held<'a> {
    type Ty = Self;
}

fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    let mut guard = count.lock().unwrap();
    *guard = 2;
    let _held = Held::Yes(guard);
}
