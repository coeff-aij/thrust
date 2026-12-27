//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// `U: Model` does not give the model of `U` one, so `W<<U as Model>::Ty>` is its fields where the
// formula stands, and has one value at `One`.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::{exists, Model};

#[derive(PartialEq)]
struct One;

impl Model for One {
    type Ty = One;
}

struct W<T>(i64, PhantomData<T>);

impl<T> PartialEq for W<T> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl<T: Model> Model for W<T> {
    type Ty = One;
}

#[requires(true)]
#[ensures(exists(|a: W<<U as Model>::Ty>, b: W<<U as Model>::Ty>| !(a == b)))]
fn g<U: Model>() {}

fn main() {
    g::<One>();
    assert!(false);
}
