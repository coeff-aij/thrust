//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::{Mutex, MutexGuard};
use thrust_models::Model;

trait Kind {
    type Held<'a>: Model;

    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(true)]
    fn change<'a>(held: &mut Self::Held<'a>);
}

struct Count;

impl Kind for Count {
    type Held<'a> = MutexGuard<'a, i64>;

    fn change<'a>(held: &mut MutexGuard<'a, i64>) {
        **held = -1;
    }
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn eat<'a, K: Kind>(mut held: K::Held<'a>) {
    K::change(&mut held);
}

fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    eat::<Count>(count.lock().unwrap());
    assert!(*count.lock().unwrap() > 0);
}
