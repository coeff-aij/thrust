//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::{Mutex, MutexGuard};
use thrust_models::Model;

trait Change {
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(true)]
    fn change(self);
}

impl Change for &mut MutexGuard<'_, i64> {
    fn change(self) {
        **self = -1;
    }
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn eat<T: Model>(mut value: T)
where
    for<'a> &'a mut T: Change,
{
    (&mut value).change();
}

// The contract of `change` leaves out the guard, so it keeps the invariant.
fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    eat(count.lock().unwrap());
    assert!(*count.lock().unwrap() > 0);
}
