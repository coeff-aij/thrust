//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A spec of a method of another crate's impl is used by a call of it. A formula states the fact
// itself, as `post!` of the method is not supported there.

extern crate proc_macro;

use proc_macro::Delimiter;
use thrust_macros::{ensures, post, requires};
use thrust_models::Model;

impl Model for Delimiter {
    type Ty = Delimiter;
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == Delimiter::Brace)]
fn _extern_spec_delimiter_clone(x: &Delimiter) -> Delimiter {
    <Delimiter as Clone>::clone(x)
}

#[requires(true)]
#[ensures(result == Delimiter::Brace)]
fn copy(x: &Delimiter) -> Delimiter {
    x.clone()
}

fn main() {}
