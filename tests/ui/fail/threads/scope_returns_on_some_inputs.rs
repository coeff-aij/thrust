//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::thread;

// The scope returns only if its thread does, which it does only of `n <= 0`.
fn wait_for_nonpositive(n: i64) {
    let mut x: i64 = 0;
    thread::scope(|s| {
        let handle = s.spawn(|| {
            while n > 0 {}
            x = 1;
            5i64
        });
        if n == 3 {
            let _ = handle.join().unwrap();
            assert!(false);
        }
    });
    assert!(x == 1);
    assert!(n == 0);
}

fn main() {
    wait_for_nonpositive(-1);
}
