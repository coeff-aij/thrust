//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The crate has a type with the name of a const parameter: of its own contracts, of the formulas
// lifted out of its bodies, and of std.rs's specification of `<[T; N]>::into_vec`.
use thrust_macros::{ensures, requires};

struct N(i64);

#[requires(N == 3)]
#[ensures(result == N)]
fn value<const N: usize>() -> usize {
    N
}

#[requires(x > 0)]
#[ensures(result == x)]
fn same<const N: usize>(x: i64, _xs: [i64; N]) -> i64 {
    thrust_macros::proof_assert!(x > 0);
    x
}

fn main() {
    assert!(value::<3>() == 4);
    assert!(same(5, [1, 2]) == 5);
}
