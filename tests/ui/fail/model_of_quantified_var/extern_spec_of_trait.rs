//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The contract of the trait's method is an extern spec, which quantifies over `Self`.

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
    fn run();
}

#[thrust::extern_spec_fn]
#[requires(forall(|a: T, b: T| a == b))]
#[ensures(true)]
fn _extern_spec_run<T: Run + Model>() {
    <T as Run>::run()
}

#[requires(true)]
#[ensures(true)]
fn g<U>()
where
    W<U>: Run,
{
    <W<U> as Run>::run();
}

impl Run for W<NoModel> {
    fn run() {
        assert!(false);
    }
}

fn main() {
    g::<NoModel>();
}
