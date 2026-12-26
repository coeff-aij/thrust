//@error-in-other-file: trait objects are made only as
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A `CoerceUnsized` struct whose pointer is made one to a trait object, beside a field that holds one.

#![feature(coerce_unsized, unsize)]
use std::marker::Unsize;
use std::ops::CoerceUnsized;

use thrust_macros::{ensures, requires};

trait Tr {
    fn m(&self) -> i64 {
        1
    }
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == 1)]
fn _extern_spec_m(t: &dyn Tr) -> i64 {
    <dyn Tr as Tr>::m(t)
}

impl Tr for *const u8 {
    fn m(&self) -> i64 {
        2
    }
}

#[thrust::trusted]
#[thrust::callable]
fn ptr() -> *const u8 {
    std::ptr::null()
}

struct Q<'a, U, T: ?Sized> {
    p: &'a T,
    u: U,
}

impl<'a, U, T: ?Sized + Unsize<V>, V: ?Sized> CoerceUnsized<Q<'a, U, V>> for Q<'a, U, T> {}

fn main() {
    let s = ptr();
    let a: Q<Option<Box<dyn Tr>>, *const u8> = Q { p: &s, u: None };
    let d: Q<Option<Box<dyn Tr>>, dyn Tr> = a;
    assert!(d.p.m() == 1);
}
