//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `duplicate` calls `T::clone` with std.rs's contract, and nothing checks the `Clone` of a type of
// another crate against it. An extern spec says what that `clone` does, and refines the contract.

extern crate proc_macro;

use proc_macro::Delimiter;
use thrust_macros::{ensures, requires};
use thrust_models::Model;

impl Model for Delimiter {
    type Ty = Delimiter;
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == *x)]
fn _extern_spec_delimiter_clone(x: &Delimiter) -> Delimiter {
    <Delimiter as Clone>::clone(x)
}

#[requires(true)]
#[ensures(result == *x)]
fn duplicate<T: Clone + Model>(x: &T) -> T {
    x.clone()
}

fn main() {
    let copy = duplicate(&Delimiter::None);
    assert!(matches!(copy, Delimiter::None));
}
