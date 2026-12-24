//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `t` states the `pre!` of `g`, but no analyzed call discharges it: only the trusted `u` calls
// `t`. So `g` must accept every argument.

use thrust_macros::{ensures, requires};
fn g(x: i32) {
    assert!(x > 0)
}

#[thrust::trusted]
#[requires(thrust_macros::pre!(g(x)))]
#[ensures(true)]
fn t(x: i32) {
    g(x)
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn u() {
    t(0)
}

fn main() {
    u()
}
