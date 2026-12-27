//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The body of `g` meets the precondition of `needs` with one model and runs it with another.

use std::any::type_name;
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

#[thrust::trusted]
#[requires(forall(|a: W<T>, b: W<T>| a == b))]
#[ensures(true)]
fn needs<T>() {
    assert!(!type_name::<T>().ends_with("NoModel"));
}

#[requires(true)]
#[ensures(true)]
fn g<U>() {
    needs::<U>();
}

fn main() {
    g::<NoModel>();
}
