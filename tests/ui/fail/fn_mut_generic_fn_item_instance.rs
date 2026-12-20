//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `g` is verified once over `F`: its contract states the precondition of `F` at 1 and that its
// result is not 0, which each caller establishes of its closure. `caller1`'s `FnMut` closure
// returns its argument plus 1; `caller2` passes the function item `dec`, whose assertion does not hold of 1.

use thrust_macros::requires;
use thrust_models::{forall, model::Closure};

#[requires(forall(|c: Closure<F>| thrust_macros::pre!(c(1))))]
#[requires(forall(|c: Closure<F>, d: Closure<F>, r: i32|
    thrust_macros::post!(thrust_models::model::Mut::new(c, d)(1), r) ==> r != 0))]
#[thrust::callable]
fn g<F: FnMut(i32) -> i32>(mut f: F) -> i32 {
    let r = f(1);
    assert!(r != 0);
    r
}

fn dec(x: i32) -> i32 {
    assert!(x > 5);
    x + 1
}

#[thrust::callable]
fn caller1() {
    let mut n = 0;
    g(|x| {
        n += 1;
        x + 1
    });
}

#[thrust::callable]
fn caller2() {
    g(dec);
}

fn main() {}
