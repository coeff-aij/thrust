//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The bound of `caller` is that of `callee`, too, which is proved with the same model.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::{exists, model::Int, Model};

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
#[ensures(exists(|a: W<T>, b: W<T>| !(a == b)))]
fn callee<T: Small>() {}

#[requires(true)]
#[ensures(true)]
fn caller<U: Small>() {
    callee::<U>();
}

fn main() {
    caller::<X>();
}
