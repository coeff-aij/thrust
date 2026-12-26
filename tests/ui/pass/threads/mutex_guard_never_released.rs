//@check-pass
//@compile-flags: -C debug-assertions=off -C opt-level=3
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Mutex;

// Nothing locks the mutex again, so the value left in it breaks no invariant.
fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    let mut guard = count.lock().unwrap();
    *guard = -1;
    let held = Some(guard);
    match held {
        None => {}
        Some(_guard) => loop {},
    }
}
