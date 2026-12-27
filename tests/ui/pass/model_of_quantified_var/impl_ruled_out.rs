//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The bound on `U` rules out the only impl of `Model` for `W<..>`.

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

impl Model for W<NoModel> {
    type Ty = Int;
}

#[requires(true)]
#[ensures(forall(|a: W<U>, b: W<U>| a == b))]
fn g<U: Model>() {}

fn main() {
    g::<One>();
}
