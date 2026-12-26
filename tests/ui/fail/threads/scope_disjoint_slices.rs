//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::thread;

fn main() {
    let mut v = [1i64, 2];
    let mut parts = v.iter_mut();
    let first = parts.next().unwrap();
    let second = parts.next().unwrap();
    thread::scope(|s| {
        s.spawn(|| *first += 10);
        s.spawn(|| *second += 20);
    });
    assert!(v[0] == 11 && v[1] == 2);
}
