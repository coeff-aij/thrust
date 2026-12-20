//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A method the trait makes callable must accept every argument, as code Thrust does not analyze
// may call it through the trait object with any.

use thrust_macros::{ensures, requires};
trait Call {
    #[thrust::callable]
    fn call(&self, x: &i64) -> bool;
}

struct S;

impl Call for S {
    fn call(&self, x: &i64) -> bool {
        assert!(*x < 10);
        *x > 0
    }
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn run(c: &dyn Call) -> bool {
    c.call(&100)
}

fn main() {
    run(&S);
}
