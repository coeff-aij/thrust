//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The contract of a function that `pre!` or `post!` names is read at the const arguments it is named
// with: a value, or the const parameter of the function whose contract names it.
use thrust_macros::{ensures, post, pre, requires};

#[requires(N > 0)]
#[ensures(result == N)]
fn size<const N: usize>() -> usize {
    N
}

#[requires(N > x)]
#[ensures(true)]
fn below<const N: usize>(x: usize) {}

#[requires(true)]
#[ensures(pre!(size::<1>()) && post!(size::<1>(), 1) && pre!(below::<2>(1)))]
fn at_values() {}

#[requires(M > 0)]
#[ensures(pre!(size::<N>()) && post!(size::<N>(), N) && pre!(below::<N>(0)))]
fn at_params<const M: usize, const N: usize>() {}

fn main() {}
