//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A non-generic trusted function that states `pre!` of a function asks only that of its caller,
// which here passes an argument `g` rejects.

use thrust_macros::{ensures, requires};
fn g(x: i32) {
    assert!(x > 0)
}

#[thrust::trusted]
#[requires(thrust_macros::pre!(g(x)))]
#[ensures(true)]
fn t1(x: i32) {
    g(x)
}

fn main() {
    t1(0)
}
