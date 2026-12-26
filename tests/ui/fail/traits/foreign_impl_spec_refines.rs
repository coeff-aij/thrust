//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of the pass test: the extern spec of the other crate's `clone` does not give std.rs's
// contract, which `duplicate` takes the call to have.

extern crate proc_macro;

use proc_macro::Delimiter;
use thrust_macros::{ensures, requires};
use thrust_models::Model;

impl Model for Delimiter {
    type Ty = Delimiter;
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(true)]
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
