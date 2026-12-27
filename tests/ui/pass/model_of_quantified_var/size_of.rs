//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The contract of `g` says nothing of the size, so it holds at `W<Big>`, too, and `h`, which calls
// `g` at its own type parameter, is accepted.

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
#[ensures(true)]
fn g<U>() -> usize {
    size_of::<W<U>>()
}

#[requires(true)]
#[ensures(true)]
fn h<U>() {
    g::<U>();
}

fn main() {
    h::<Big>();
    h::<One>();
}
