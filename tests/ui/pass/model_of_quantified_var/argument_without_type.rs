//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The logic has no type for `f64`. The contract of `first` does not name the argument, and the model
// of `V<T>` is the same at every `T`.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::Int, Model};

#[derive(PartialEq)]
struct One;

impl Model for One {
    type Ty = One;
}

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

struct V<T>(i64, PhantomData<T>);

impl<T> PartialEq for V<T> {
    #[thrust::trusted]
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl<T> Model for V<T> {
    type Ty = Int;
}

#[requires(true)]
#[ensures(forall(|a: W<T>, b: W<T>| a == b))]
fn first<T, S>() {}

#[requires(true)]
#[ensures(forall(|a: V<T>| a == a))]
fn same_model<T>() {}

#[requires(true)]
#[ensures(true)]
fn caller<U>() {
    first::<U, f64>();
    same_model::<(U, f64)>();
}

fn main() {
    caller::<One>();
}
