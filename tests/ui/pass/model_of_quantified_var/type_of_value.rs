//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The contract speaks only of a value, so `echo` is analyzed again at `NoModel`.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::{model::Int, Model};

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

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn make<U>() -> W<U> {
    W(PhantomData)
}

#[requires(true)]
#[ensures(result == x)]
fn echo<U>(x: W<U>) -> W<U> {
    x
}

fn main() {
    echo::<One>(make());
    echo::<NoModel>(make());
}
