//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1 THRUST_CHECK_OVERFLOW=all

use std::sync::Mutex;
use std::thread;

// The mutex holds the largest `i32` when the thread adds to it, so the addition overflows.
fn main() {
    let count: Mutex<i32> = Mutex::new(i32::MAX);
    thread::scope(|s| {
        s.spawn(|| {
            let mut count = count.lock().unwrap();
            *count += 1;
        });
    });
}
