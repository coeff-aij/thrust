//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// `W<U>` has no model where the formula stands, and `W<NoModel>` has one with more values than its
// field.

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

#[requires(true)]
#[ensures(forall(|a: W<U>, b: W<U>| a == b))]
fn g<U>() {}

fn main() {
    g::<NoModel>();
    assert!(false);
}
