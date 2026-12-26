//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Nothing checks an impl of another crate against std.rs's contract of `Clone::clone`, which `post!`
// reads at `T`. At `Delimiter` it would read the spec here, which says something else.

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
#[ensures(post!(<T as Clone>::clone(x), *x))] //~ ERROR: a method of another crate
fn same<T: Clone + Model>(x: &T) {}

fn main() {
    let x = Delimiter::None;
    same(&x);
    assert!(x == Delimiter::Brace);
}
