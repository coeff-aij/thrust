//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The fact a generic function proves of its type parameter is not false at `Infallible`, so what
// follows the call is still checked.
use std::convert::Infallible;
use thrust_models::{exists, Model};

#[thrust_macros::ensures(exists(|x: T::Ty| x == x))]
fn some_value<T: Model>() {}

fn main() {
    some_value::<Infallible>();
    let x = 0i64;
    assert!(x == 1);
}
