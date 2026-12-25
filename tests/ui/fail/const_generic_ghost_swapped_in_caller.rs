//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A function without a contract is analyzed at the arguments of its caller, whose const parameters
// are numbered differently: a call in it passes on its own ghost argument all the same.
use thrust_macros::{ensures, requires};

#[requires(N > 0)]
#[ensures(true)]
fn needs_positive<const N: usize>() {}

fn passes_first<T, const A: usize, const B: usize>(t: T) {
    needs_positive::<A>()
}

#[requires(M > 0)]
#[ensures(true)]
fn f<T, const M: usize, const N: usize>(t: T) {
    passes_first::<T, N, M>(t)
}

fn main() {}
