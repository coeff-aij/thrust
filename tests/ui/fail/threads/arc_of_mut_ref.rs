//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::sync::Arc;

// Dropping one owner does not end the borrow the other still holds.
fn main() {
    let mut x: i64 = 0;
    let mut written = false;
    {
        let a = Arc::new(&mut x);
        {
            let _b = Arc::clone(&a);
        }
        if let Ok(r) = Arc::try_unwrap(a) {
            *r = 5;
            written = true;
        }
    }
    if written {
        assert!(x == 0);
    }
}
