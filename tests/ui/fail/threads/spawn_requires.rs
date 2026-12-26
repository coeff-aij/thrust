//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::thread;

// What the thread asserts is required where it is spawned.
fn check(n: i64) {
    thread::spawn(move || assert!(n > 0));
}

fn main() {
    check(0);
}
