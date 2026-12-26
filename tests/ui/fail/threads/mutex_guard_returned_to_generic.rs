//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

fn run<T, F: FnOnce() -> T>(f: F) {
    f();
}

// `run` drops the guard the closure returns.
fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    run(|| {
        let mut guard = count.lock().unwrap();
        *guard = -1;
        guard
    });
    assert!(*count.lock().unwrap() > 0);
}
