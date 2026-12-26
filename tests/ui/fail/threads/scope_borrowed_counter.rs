//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::thread;

// `scope` returns after the thread it spawned, without a `join`.
fn main() {
    let mut x: i64 = 0;
    thread::scope(|s| {
        s.spawn(|| x += 1);
    });
    assert!(x == 0);
}
