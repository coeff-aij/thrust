//@compile-flags: -C debug-assertions=off

// Not every value of the field is one of the wrapper.
#![feature(rustc_attrs)]
#![allow(internal_features)]
use thrust_models::Model;

#[repr(transparent)]
#[rustc_layout_scalar_valid_range_end(9)]
struct Digit(u8);

impl Model for Digit {
    type Ty = <u8 as Model>::Ty;
}

#[thrust::callable]
fn cast(n: &u8) -> &Digit {
    unsafe { &*(n as *const u8 as *const Digit) } //~ ERROR: taking a raw pointer is not supported: its model carries no information
}

fn main() {}
