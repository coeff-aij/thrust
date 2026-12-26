//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::thread;

// A scope waits for its threads, so nothing after one that never returns runs; its body does.
fn main() {
    thread::scope(|s| {
        s.spawn(|| loop {});
        assert!(false);
    });
}
