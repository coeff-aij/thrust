//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::thread;

#[thrust_macros::requires(false)]
#[thrust_macros::ensures(result == 1)]
fn work() -> i64 {
    1
}

fn main() {
    let handle = thread::spawn(work);
    assert!(handle.join().unwrap() == 1);
}
