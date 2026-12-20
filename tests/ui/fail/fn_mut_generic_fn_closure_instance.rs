//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A generic function whose contract states the precondition of `F` at its call is verified once
// over `F`; each caller establishes that precondition of its closure. `caller1`'s `FnMut` closure
// has none, and `caller`'s closure, of kind `Fn` with a written contract, needs `x > 5`, which does not hold at 1.

use thrust_models::{forall, model::Closure};
use thrust_macros::requires;

#[requires(forall(|c: Closure<F>| thrust_macros::pre!(c(1))))]
#[thrust::callable]
fn g<F: FnMut(i32) -> i32>(mut f: F) -> i32 {
    f(1)
}

#[thrust::callable]
fn caller() {
    let f =
        #[thrust_macros::requires(x > 5)]
        #[thrust_macros::ensures(result == x)]
        |x: i32| -> i32 { x };
    g(f);
}

#[thrust::callable]
fn caller1() {
    let mut n = 0;
    g(|x| {
        n += 1;
        x + 1
    });
}

fn main() {}
