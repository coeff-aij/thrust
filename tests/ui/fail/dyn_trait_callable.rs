//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `#[thrust::callable]` on a trait method without a body is the contract of each impl's method,
// which has to accept every argument: code Thrust does not analyze calls it through a trait object.

use thrust_macros::{ensures, requires};
trait Tr {
    #[thrust::callable]
    fn m(&self);
}

impl Tr for i64 {
    fn m(&self) {
        assert!(*self > 5);
    }
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn run(x: &dyn Tr) {
    x.m()
}

fn main() {
    run(&1i64);
}
