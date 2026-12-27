//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::{Mutex, MutexGuard};

use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[thrust::trusted]
#[requires(thrust_macros::pre!(f(t)))]
#[ensures(true)]
fn run_drop<T: Model, F: FnOnce(T) -> T>(t: T, f: F) {
    drop(f(t))
}

// `write` has a contract and is run at `u8` only by `in_generic`, which is analyzed over its `T`
// alone. The closure is checked over the type parameter of `write`.
#[requires(true)]
#[ensures(true)]
fn write<G>(slot: &Mutex<i64>, _tag: Option<G>) {
    run_drop(slot.lock().unwrap(), |mut held: MutexGuard<'_, i64>| {
        *held = -1;
        held
    })
}

fn in_generic<T>(slot: &Mutex<i64>) {
    write::<T>(slot, None)
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn start(slot: &Mutex<i64>) {
    in_generic::<u8>(slot)
}

fn main() {
    let slot = Mutex::new(1i64);
    start(&slot);
    assert!(*slot.lock().unwrap() > 0);
}
