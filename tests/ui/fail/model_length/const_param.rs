//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// A const parameter gives the length: the model exchanges the two arrays, and `Pair<1, 2>` has other
// lengths than its fields. The contract of `pair` is checked once, for every `M` and `N`.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Pair<const M: usize, const N: usize>([i64; M], [i64; N]);

impl<const M: usize, const N: usize> Model for Pair<M, N> {
    type Ty = ([i64; N], [i64; M]);
}

#[requires(true)]
#[ensures(result.0.len() == a.len())]
fn pair<const M: usize, const N: usize>(a: [i64; M], b: [i64; N]) -> Pair<M, N> {
    Pair(a, b)
}

fn main() {
    let ab = pair([1], [2, 3]);
    assert!(false);
}
