//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::{Mutex, MutexGuard};

// The contract shows the guard, but Thrust does not see that `Option::and` drops it, so the
// guarded value has to satisfy the invariant at the call.
#[thrust::extern_spec_fn]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn _extern_spec_and<'a>(guard: Option<MutexGuard<'a, i64>>, other: Option<i64>) -> Option<i64> {
    Option::and(guard, other)
}

fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    let mut guard = count.lock().unwrap();
    *guard = -1;
    let _ = Some(guard).and(Some(1_i64));
    assert!(*count.lock().unwrap() > 0);
}
