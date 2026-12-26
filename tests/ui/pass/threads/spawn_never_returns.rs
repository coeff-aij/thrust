//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::thread;

// Nothing after the `join` of a thread that never returns runs; what is before it does.
fn main() {
    let handle = thread::spawn(|| -> i64 { loop {} });
    let _ = handle.join().unwrap();
    assert!(false);
}
