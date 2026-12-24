//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A contract on a function with an `impl Trait` argument and a generic parameter its signature does
// not name: the call the macros write gives the parameter.

#[thrust_macros::requires(x >= 0 && x % 2 == 0)]
#[thrust_macros::ensures(2 * result == x)]
fn half<const N: usize>(x: i64, _tag: impl Copy) -> i64 {
    x / 2
}

fn main() {
    assert!(half::<3>(8, 'c') == 5);
}
