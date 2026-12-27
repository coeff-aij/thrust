//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::{Mutex, MutexGuard};

use thrust_macros::{ensures, requires};
use thrust_models::Model;

trait Change<H> {
    fn change(&self, held: &mut H);
}

impl<'a> Change<MutexGuard<'a, i64>> for u8 {
    fn change(&self, held: &mut MutexGuard<'a, i64>) {
        **held = -1;
    }
}

// Only `start` runs `go` with a guard as `H`, and the contracts show no guard.
#[requires(true)]
#[ensures(true)]
fn go<H: Model, C: Change<H> + Model>(mut held: H, by: C) {
    by.change(&mut held);
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn start(slot: &Mutex<i64>) {
    go(slot.lock().unwrap(), 1u8)
}

fn main() {
    let slot = Mutex::new(1i64);
    start(&slot);
    assert!(*slot.lock().unwrap() > 0);
}
