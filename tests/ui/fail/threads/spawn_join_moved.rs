//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::thread;

// The vector moves into the thread and back through `join`.
fn main() {
    let mut v: Vec<i64> = Vec::new();
    v.push(1);
    let handle = thread::spawn(move || {
        v.push(41);
        v
    });
    let v = handle.join().unwrap();
    assert!(v.len() == 2 && v[0] + v[1] == 43);
}
