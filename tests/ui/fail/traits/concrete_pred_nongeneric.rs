//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;
trait A {
    #[predicate]
    fn p(self) -> bool;
}

#[derive(PartialEq)]
struct X(i64);

impl Model for X {
    type Ty = X;
}

impl A for X {
    #[predicate]
    fn p(self) -> bool {
        self.0 > 0
    }
}

#[requires(true)]
#[ensures(X::p(result))]
fn target() -> X {
    X(0)
}

fn main() {}
