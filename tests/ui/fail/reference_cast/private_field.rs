//@compile-flags: -C debug-assertions=off

// A `Cell` is written through a shared reference, as the value of an `&i64` may not be. The field
// that rules this cast out in safe code is private to the module of `Cell`.
use std::cell::{Cell, UnsafeCell};
use thrust_models::Model;

impl Model for UnsafeCell<i64> {
    type Ty = <i64 as Model>::Ty;
}

impl Model for Cell<i64> {
    type Ty = <i64 as Model>::Ty;
}

#[thrust::callable]
fn cast(n: &i64) -> &Cell<i64> {
    unsafe { &*(n as *const i64 as *const Cell<i64>) } //~ ERROR: taking a raw pointer is not supported: its model carries no information
}

fn main() {}
