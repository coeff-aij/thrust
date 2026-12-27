//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;
use thrust_models::Model;

trait Clear {
    #[thrust_macros::requires(true)]
    #[thrust_macros::ensures(true)]
    fn clear(self);
}

impl<T: Model> Clear for &mut Option<T> {
    fn clear(self) {
        *self = None;
    }
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn run<C: Clear + Model>(slot: C) {
    slot.clear()
}

fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    let mut guard = count.lock().unwrap();
    *guard = -1;
    let mut slot = Some(guard);
    run(&mut slot);
    match slot {
        None => {}
        Some(_guard) => loop {},
    }
    assert!(*count.lock().unwrap() > 0);
}
