//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The bound of `caller` gives `W<U>` a model that `callee`, proved with the fields, does not see.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::Int, Model};

struct X;

struct W<T>(PhantomData<T>);

impl<T> PartialEq for W<T> {
    #[thrust::trusted]
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

trait Small {}

impl Small for X {}

impl<T: Small> Model for W<T> {
    type Ty = Int;
}

#[requires(true)]
#[ensures(forall(|a: W<T>, b: W<T>| a == b))]
fn callee<T>() {}

#[requires(true)]
#[ensures(true)]
fn caller<U: Small>() {
    callee::<U>();
    //~^ ERROR: its body cannot be checked at that model over the type parameters of its caller
    //~| HELP: written on `callee`, too, the bound of `caller` that gives `W<U>` this model
    assert!(false);
}

fn main() {
    caller::<X>();
}
