//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// A const parameter gives the length of each array, in the model as in the fields.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Pair<const M: usize, const N: usize>([i64; M], [i64; N]);

impl<const M: usize, const N: usize> Model for Pair<M, N> {
    type Ty = ([i64; M], [i64; N]);
}

#[requires(true)]
#[ensures(result.0.len() == a.len())]
fn pair<const M: usize, const N: usize>(a: [i64; M], b: [i64; N]) -> Pair<M, N> {
    Pair(a, b)
}

fn main() {
    let ab = pair([1], [2, 3]);
    let n = ab.1.len();
    assert!(n == 2);
}
