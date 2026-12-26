//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Arc;

fn main() {
    let a = Arc::new(1i64);
    let v = match Arc::try_unwrap(a) {
        Ok(v) => v,
        Err(a) => *a + 1,
    };
    assert!(v == 1);
}
