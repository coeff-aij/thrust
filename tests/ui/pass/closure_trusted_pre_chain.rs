//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A `pre!` two predicates deep counts as stated: each predicate's body is translated at its
// call's generic arguments, the inner one's and then the outer one's.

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
    apply(|x: i32| assert!(x > 0), 1);
}
