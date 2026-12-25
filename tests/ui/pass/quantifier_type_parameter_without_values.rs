//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A type parameter counts as having values: what a generic function proves of all of them holds at
// `Infallible` too, whose sort has a value.
use std::convert::Infallible;
use thrust_models::{exists, Model};

#[thrust_macros::ensures(exists(|x: T::Ty| x == x))]
fn some_value<T: Model>() {}

fn main() {
    some_value::<Infallible>();
    thrust_macros::proof_assert!(true);
}
