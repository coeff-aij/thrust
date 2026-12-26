//@no-rustfix
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

#[thrust::trusted]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(*result == value)]
fn leak<'a, T: thrust_models::Model + 'a>(value: T) -> &'a mut T {
    Box::leak(Box::new(value))
}

// The mutex stays locked, but `into_inner` gives what is written through the `&mut`.
fn main() { //~ ERROR: `leak` takes a `MutexGuard` and may give back a `&mut` to one
    let count: Mutex<i64> = Mutex::new(1);
    {
        let guard = leak(count.lock().unwrap());
        **guard = -1;
    }
    assert!(count.into_inner().unwrap() > 0);
}
