//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::thread;
use thrust_macros::ghost;
use thrust_models::Ghost;

// Dropping the handle drops the ghost, which does not end the borrow it keeps.
fn main() {
    let mut n: i64 = 0;
    let p = &mut n;
    let g: Ghost<&mut i64> = ghost!(|p: &mut i64| -> &mut i64 { p });
    thread::scope(|s| {
        let _handle = s.spawn(move || g);
    });
    *p = 5;
    assert!(n == 7);
}
