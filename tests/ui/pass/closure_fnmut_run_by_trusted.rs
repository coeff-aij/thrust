//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The contract of `go` states what it needs of `f`, so it holds for every closure, also for that of
// a trusted function.

use thrust_macros::{ensures, post, pre, requires};
use thrust_models::{
    forall,
    model::{Closure, Int, Mut},
};

#[requires(
    forall(|c: Closure<F>| pre!(c(1)))
    && forall(|c: Closure<F>, d: Closure<F>, r: Int| !post!(Mut::new(c, d)(1), r) || r > 0)
)]
#[ensures(true)]
fn go<F: FnMut(i64) -> i64>(mut f: F) {
    let r = f(1);
    assert!(r > 0);
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn start() {
    go(|_x| 5)
}

fn main() {
    let mut called = 0;
    go(|_x| {
        called += 1;
        3
    });
    start()
}
