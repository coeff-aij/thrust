//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// As `fail/traits/closure_of_trusted_at_blanket_impl.rs`, where the trusted function passes a function
// of the crate, whose body is checked for the call.

use thrust_macros::{ensures, requires};

trait Runs {
    fn run(&self);
}

impl<F: Fn() -> i64> Runs for F {
    fn run(&self) {
        self();
    }
}

#[thrust::callable]
fn go<R: Runs>(r: R) {
    r.run();
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn start() {
    go(one);
}

fn one() -> i64 {
    1
}

fn main() {
    start();
}
