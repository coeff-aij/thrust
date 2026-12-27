//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// As the failing test, where `Self` has a model.

use std::marker::PhantomData;

use thrust_macros::{ensures, law, predicate, requires};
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

trait Tr: Sized {
    #[predicate]
    fn holds() -> bool;

    #[law]
    #[requires(forall(|a: W<Self>, b: W<Self>| a == b))]
    #[ensures(Self::holds())]
    fn holds_at_one_value() {}

    #[requires(Self::holds())]
    #[ensures(true)]
    fn run();
}

#[requires(true)]
#[ensures(true)]
fn f<U: Tr>() {
    U::run();
}

impl Tr for i64 {
    #[predicate]
    fn holds() -> bool {
        true
    }

    fn run() {}
}

fn main() {
    f::<i64>();
}
