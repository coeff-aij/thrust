//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// `needs` quantifies over its own parameter, which is `W<U>` in `g`. The impl runs at `W<NoModel>`.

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

trait Run: PartialEq + Sized {
    #[requires(forall(|a: Self, b: Self| a == b))]
    #[ensures(true)]
    fn run();
}

#[requires(forall(|a: T, b: T| a == b))]
#[ensures(true)]
fn needs<T: Run>() {
    T::run();
}

#[requires(true)]
#[ensures(true)]
fn g<U>()
where
    W<U>: Run,
{
    needs::<W<U>>();
}

impl Run for W<NoModel> {
    fn run() {
        assert!(false);
    }
}

fn main() {
    g::<NoModel>();
}
