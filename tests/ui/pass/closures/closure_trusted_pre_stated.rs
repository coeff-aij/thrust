//@check-pass
//@compile-flags: -C debug-assertions=off
// The twin of `fail/closures/closure_trusted_pre_stated.rs`: the stated `pre!` holds at the call,
// and the closure need not accept other arguments.

use thrust_macros::{ensures, requires};
#[thrust::trusted]
#[requires(thrust_macros::pre!(f(x)))]
#[ensures(true)]
fn apply_pre<F: Fn(i32)>(f: F, x: i32) {
    f(x)
}

fn main() {
    apply_pre(|x: i32| assert!(x > 0), 1);
}
