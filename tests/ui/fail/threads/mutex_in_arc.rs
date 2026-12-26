//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::{Arc, Mutex};
use std::thread;

fn main() {
    let shared: Arc<Mutex<i64>> = Arc::new(Mutex::new(1));
    let other = Arc::clone(&shared);
    let handle = thread::spawn(move || {
        *other.lock().unwrap() = 10;
    });
    let seen = *shared.lock().unwrap();
    assert!(seen == 1);
    handle.join().unwrap();
}
