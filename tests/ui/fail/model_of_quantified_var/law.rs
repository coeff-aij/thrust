//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The law gives `Self::holds()` where `W<Self>` has one value, and `f` uses it at its type parameter.

use std::marker::PhantomData;

use thrust_macros::{ensures, law, predicate, requires};
use thrust_models::{forall, model::Int, Model};

#[derive(PartialEq)]
struct One;

impl Model for One {
    type Ty = One;
}

struct NoModel;

struct W<T>(PhantomData<T>);

impl<T> PartialEq for W<T> {
    #[thrust::trusted]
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

trait Tr: Sized {
    #[predicate]
    fn holds() -> bool;

    #[law]
    #[requires(forall(|a: W<Self>, b: W<Self>| a == b))]
    #[ensures(Self::holds())]
    fn holds_at_one_value() {}

    #[requires(Self::holds())]
    #[ensures(true)]
    fn run();
}

#[requires(true)]
#[ensures(true)]
fn f<U: Tr>() {
    U::run();
}

impl Tr for NoModel {
    #[predicate]
    fn holds() -> bool {
        false
    }

    fn run() {
        assert!(false);
    }
}

fn main() {
    f::<NoModel>();
}
