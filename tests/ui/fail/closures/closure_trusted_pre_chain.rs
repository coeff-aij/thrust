//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The twin of `pass/closures/closure_trusted_pre_chain.rs`: the `pre!` stated two predicates deep
// does not hold at the call.

use thrust_macros::{ensures, predicate, requires};
#[predicate]
fn inner<G: Fn(i32)>(g: G, x: i32) -> bool {
    thrust_macros::pre!(g(x))
}

#[predicate]
fn outer<H: Fn(i32)>(h: H, x: i32) -> bool {
    inner(h, x)
}

#[thrust::trusted]
#[requires(outer(f, x))]
#[ensures(true)]
fn apply<F: Fn(i32)>(f: F, x: i32) {
    f(x)
}

fn main() {
    apply(|x: i32| assert!(x > 0), 0);
}
