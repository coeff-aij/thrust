//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As in `size_of.rs`, in a function that `g` calls and that is proved with its contract.

use std::mem::size_of;

use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::Int, Model};

#[derive(PartialEq)]
struct One;

impl Model for One {
    type Ty = One;
}

struct Big(i64);

struct W<T>(T);

impl<T> PartialEq for W<T> {
    #[thrust::trusted]
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl<T: Model> Model for W<T> {
    type Ty = One;
}

impl Model for W<Big> {
    type Ty = Int;
}

// Holds of the types the program uses it at: those of size 0 are the ones with one value.
#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures((result == 0) == forall(|a: S, b: S| a == b))]
fn _extern_spec_size_of<S: Model + PartialEq>() -> usize {
    size_of::<S>()
}

#[requires(true)]
#[ensures((result == 0) == forall(|a: W<T>, b: W<T>| a == b))]
fn size<T>() -> usize {
    size_of::<W<T>>()
}

#[requires(true)]
#[ensures(result == 0)]
fn g<U>() -> usize {
    size::<U>()
}

fn main() {
    let n = g::<Big>();
    assert!(n == 0);
}
