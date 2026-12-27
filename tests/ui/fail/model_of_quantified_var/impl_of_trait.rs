//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `trait_parameter`, with an impl that meets the contract for `W<X>` and a call at `W<NoModel>`.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::Int, Model};

struct NoModel;

struct W<T>(PhantomData<T>);

impl<T> PartialEq for W<T> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Model for W<NoModel> {
    type Ty = Int;
}

trait Run<B: PartialEq> {
    #[requires(true)]
    #[ensures(forall(|a: B, b: B| a == b))]
    fn run();
}

struct Runner;

impl<X> Run<W<X>> for Runner {
    fn run() {}
}

fn main() {
    <Runner as Run<W<NoModel>>>::run();
    assert!(false);
}
