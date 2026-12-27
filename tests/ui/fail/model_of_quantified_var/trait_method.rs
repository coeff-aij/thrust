//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// `f` meets the precondition of `Run::run` over `Self`, and `NoModel` takes it at `NoModel`.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::Int, Model};

#[derive(PartialEq)]
struct One;

impl Model for One {
    type Ty = One;
}

struct NoModel;

struct W<T>(PhantomData<T>);

impl<T: Model> PartialEq for W<T> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl<T: Model> Model for W<T> {
    type Ty = One;
}

impl Model for W<NoModel> {
    type Ty = Int;
}

trait Run: Sized {
    #[requires(forall(|a: W<Self>, b: W<Self>| a == b))]
    #[ensures(true)]
    fn run();
}

impl Run for NoModel {
    fn run() {
        assert!(false);
    }
}

#[requires(true)]
#[ensures(true)]
fn f<U: Run>() {
    U::run();
}

fn main() {
    f::<NoModel>();
}
