//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The type is that of a field of the variable, whose own type has no model.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::{forall, Model};

#[derive(PartialEq)]
struct One;

impl Model for One {
    type Ty = One;
}

struct NoModel;

struct W<T>(i64, PhantomData<T>);

impl<T: Model> PartialEq for W<T> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl<T: Model> Model for W<T> {
    type Ty = One;
}

struct Outer<T>(W<T>);

#[requires(true)]
#[ensures(forall(|a: Outer<U>, b: Outer<U>| a.0 == b.0))]
fn g<U>() {}

fn main() {
    g::<NoModel>();
    assert!(false);
}
