//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_THREADS=1

use std::thread;
use thrust_macros::ghost;
use thrust_models::Ghost;

struct Pair<'a> {
    q: &'a mut i64,
    g: Ghost<&'a mut i64>,
}

// Dropping the handle ends the borrow `q`, not the one its ghost keeps.
fn main() {
    let mut n: i64 = 0;
    let mut m: i64 = 1;
    let p = &mut n;
    let g: Ghost<&mut i64> = ghost!(|p: &mut i64| -> &mut i64 { p });
    let q = &mut m;
    thread::scope(|s| {
        let _handle = s.spawn(move || Pair { q, g });
    });
    *p = 5;
    assert!(n == 7);
}
