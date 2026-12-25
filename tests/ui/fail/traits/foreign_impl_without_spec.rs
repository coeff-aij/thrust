//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `duplicate` calls `T::clone` with std.rs's contract, and nothing checks the `Clone` of a type of
// another crate against it, so `duplicate` is not used at such a type without a spec of its `clone`.

extern crate proc_macro;

use proc_macro::Delimiter;
use thrust_macros::{ensures, requires};
use thrust_models::Model;

impl Model for Delimiter {
    type Ty = Delimiter;
}

#[requires(true)]
#[ensures(result == *x)]
fn duplicate<T: Clone + Model>(x: &T) -> T {
    x.clone()
}

fn main() { //~ ERROR: uses `duplicate`, which reaches a call of `std::clone::Clone::clone`
    let copy = duplicate(&Delimiter::None);
    assert!(matches!(copy, Delimiter::None));
}
