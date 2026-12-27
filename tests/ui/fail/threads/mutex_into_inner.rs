//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;
use std::thread;

fn main() {
    let largest: Mutex<i64> = Mutex::new(0);
    thread::scope(|s| {
        s.spawn(|| {
            let mut largest = largest.lock().unwrap();
            if *largest < 8 {
                *largest = 8;
            }
        });
    });
    let largest = largest.into_inner().unwrap();
    assert!(0 <= largest && largest < 8);
}
