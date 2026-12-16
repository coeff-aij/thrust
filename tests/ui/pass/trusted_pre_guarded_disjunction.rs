//@check-pass
//@compile-flags: -C debug-assertions=off
// A `pre!` in a disjunct, as the std specifications guard it, is a precondition the trusted
// function states: its caller discharges `g`'s precondition at `x = 1`.

use thrust_macros::{ensures, requires};
fn g(x: i32) {
    assert!(x > 0)
}

#[thrust::trusted]
#[requires(x < 0 || thrust_macros::pre!(g(x)))]
#[ensures(true)]
fn t1(x: i32) {
    g(x)
}

fn main() {
    t1(1)
}
