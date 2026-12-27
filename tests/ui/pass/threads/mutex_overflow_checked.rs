//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1 THRUST_CHECK_OVERFLOW=all

use std::sync::Mutex;
use std::thread;

// What the mutex holds stays below the bound that each thread tests, so no addition overflows.
fn main() {
    let count: Mutex<i32> = Mutex::new(0);
    thread::scope(|s| {
        s.spawn(|| {
            let mut count = count.lock().unwrap();
            if *count < 100 {
                *count += 1;
            }
        });
    });
    let total = *count.lock().unwrap();
    assert!(total <= 100);
}
