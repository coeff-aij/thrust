//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Arc;
use std::thread;

fn main() {
    let shared = Arc::new(5i64);
    let theirs = Arc::clone(&shared);
    let handle = thread::spawn(move || *theirs + 1);
    assert!(*shared + 1 == handle.join().unwrap() && *shared == 6);
}
