//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::{Mutex, MutexGuard};
use thrust_models::Model;

trait Op<T: Model> {
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(true)]
    fn run(&self, value: &mut T);
}

struct Set;

impl Model for Set {
    type Ty = Self;
}

impl<'a> Op<MutexGuard<'a, i64>> for Set {
    fn run(&self, value: &mut MutexGuard<'a, i64>) {
        **value = -1;
    }
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn with<T: Model, O: Op<T> + Model>(mut value: T, op: O) {
    op.run(&mut value);
}

fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    with(count.lock().unwrap(), Set);
    assert!(*count.lock().unwrap() > 0);
}
