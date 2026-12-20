//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `g` is verified once over `F`, its contract stating the precondition of `F` at 1; its body
// calls itself at the function item `inc`, so each caller establishes that precondition of the
// closure it passes and the recursive call of `inc`'s.

use thrust_macros::requires;
use thrust_models::{forall, model::Closure};

#[requires(forall(|c: Closure<F>| thrust_macros::pre!(c(1))))]
#[thrust::callable]
fn g<F: FnMut(i32) -> i32>(mut f: F, n: i32) -> i32 {
    if n <= 0 {
        f(1)
    } else {
        g(inc, n - 1)
    }
}

fn inc(x: i32) -> i32 {
    x + 1
}

#[thrust::callable]
fn caller() {
    let mut k = 0;
    g(
        |x| {
            k += 1;
            x
        },
        2,
    );
}

fn main() {}
