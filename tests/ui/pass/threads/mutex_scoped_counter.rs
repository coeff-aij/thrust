//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;
use std::thread;

// Each thread keeps `count >= 0`, which is found as what the mutex holds between the locks.
fn main() {
    let count: Mutex<i64> = Mutex::new(0);
    thread::scope(|s| {
        s.spawn(|| *count.lock().unwrap() += 1);
        s.spawn(|| *count.lock().unwrap() += 2);
    });
    let total = *count.lock().unwrap();
    assert!(total >= 0);
}
