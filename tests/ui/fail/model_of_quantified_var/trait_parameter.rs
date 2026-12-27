//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The contract of `Run::run` quantifies over the parameter of the trait. `f` meets it for `W<X>`, read
// as its field, and the impl takes it at `W<NoModel>`.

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
    #[requires(forall(|a: B, b: B| a == b))]
    #[ensures(true)]
    fn run();
}

struct Runner;

impl Run<W<NoModel>> for Runner {
    fn run() {
        assert!(false);
    }
}

#[requires(true)]
#[ensures(true)]
fn f<X, R: Run<W<X>>>() {
    R::run();
}

fn main() {
    f::<NoModel, Runner>();
}
