//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `collect` into a `Vec` holds what the iterator produced up to its completion.
// Fail twin: the first item is the range's start.

use thrust_macros::{ensures, requires};
#[requires(0 < n)]
#[ensures(true)]
fn range_vec(n: usize) {
    let v: Vec<usize> = (0..n).collect();
    assert!(v.len() == n);
    assert!(v[0] == 1);
}

fn main() {
    range_vec(3);
}
