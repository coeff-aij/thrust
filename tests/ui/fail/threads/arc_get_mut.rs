//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Arc;

// `get_mut` gives the value only to its one owner, which the caller cannot rely on.
fn main() {
    let mut a = Arc::new(1i64);
    if let Some(r) = Arc::get_mut(&mut a) {
        *r = 2;
    }
    assert!(*a == 2);
}
