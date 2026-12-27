//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::ops::DerefMut;
use std::sync::Mutex;

fn set<G: DerefMut<Target = i64>>(mut place: G) {
    *place = -1;
}

// `set` changes what the guard guards and releases it, and sees only a `DerefMut`.
fn main() {
    let count: Mutex<i64> = Mutex::new(1);
    set(count.lock().unwrap());
    assert!(*count.lock().unwrap() > 0);
}
