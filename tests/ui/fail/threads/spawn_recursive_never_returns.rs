//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::thread;

fn count(n: i64) -> i64 {
    let handle = thread::spawn(move || count(n + 1));
    handle.join().unwrap()
}

// Nothing holds of the result of a thread that waits for ever.
fn main() {
    let _handle = thread::spawn(|| count(0));
    let x: i64 = 1;
    assert!(x == 0);
}
