//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::thread;

// The closure's contract, with its loop's invariant, is inferred.
fn count_to(n: i64) -> i64 {
    let handle = thread::spawn(move || {
        let mut i = 0;
        while i < n {
            i += 1;
        }
        i
    });
    handle.join().unwrap()
}

fn main() {
    assert!(count_to(3) == 2);
}
