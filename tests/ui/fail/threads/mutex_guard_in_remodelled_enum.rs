//@no-rustfix
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::{Mutex, MutexGuard};
use thrust_models::model::Int;
use thrust_models::Model;

enum Held<'a> {
    Yes(MutexGuard<'a, i64>),
    No,
}

// The model has no part for the guard, so what `held` leaves in the mutex is not known.
impl<'a> Model for Held<'a> {
    type Ty = Option<Int>;
}

fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    let mut guard = count.lock().unwrap();
    *guard = 2;
    let _held = Held::Yes(guard); //~ ERROR: may own a `MutexGuard`, whose release Thrust would not see
}
