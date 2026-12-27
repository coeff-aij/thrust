//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `other_impl`, with the quantifier in a predicate that the contract calls.

use std::marker::PhantomData;

use thrust_macros::{ensures, predicate, requires};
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

#[predicate]
fn one_value<U>() -> bool {
    forall(|a: W<U>, b: W<U>| a == b)
}

#[requires(true)]
#[ensures(one_value::<U>())]
fn g<U>() {}

fn main() {
    g::<NoModel>();
    assert!(false);
}
