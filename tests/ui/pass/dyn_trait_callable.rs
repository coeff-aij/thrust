//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `#[thrust::callable]` on a trait method without a body is the contract of each impl's method and
// of a call through a trait object, in code Thrust does not analyze and in verified code.

use thrust_macros::{ensures, requires};
trait Tr {
    #[thrust::callable]
    fn m(&self);
}

impl Tr for i64 {
    fn m(&self) {
        assert!(*self > 5 || *self <= 5);
    }
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn run(x: &dyn Tr) {
    x.m()
}

#[thrust::callable]
fn run_verified(x: &dyn Tr) {
    x.m()
}

fn main() {
    run(&1i64);
    run_verified(&1i64);
}
