//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An unsize coercion that makes a slice makes no trait object, also where another field holds one: the last
// field of a struct, through `&` and `&mut`, and the pointer of a `CoerceUnsized` struct.

#![feature(coerce_unsized, unsize)]
use std::marker::Unsize;
use std::ops::CoerceUnsized;

use thrust_macros::{ensures, requires};

trait Tr {
    #[requires(true)]
    #[ensures(result == 1)]
    fn m(&self) -> i64;
}

struct W<U, T: ?Sized> {
    u: U,
    t: T,
}

struct Q<'a, U, T: ?Sized> {
    p: &'a T,
    u: U,
}

impl<'a, U, T: ?Sized + Unsize<V>, V: ?Sized> CoerceUnsized<Q<'a, U, V>> for Q<'a, U, T> {}

fn main() {
    let mut w: W<Option<Box<dyn Tr>>, [i64; 2]> = W { u: None, t: [1, 2] };
    let d: &W<Option<Box<dyn Tr>>, [i64]> = &w;
    assert!(d.t.len() == 2);
    let d: &mut W<Option<Box<dyn Tr>>, [i64]> = &mut w;
    assert!(d.t.len() == 2);

    let a = [1_i64];
    let q: Q<Option<Box<dyn Tr>>, [i64; 1]> = Q { p: &a, u: None };
    let q: Q<Option<Box<dyn Tr>>, [i64]> = q;
    assert!(q.p.len() == 1);
}
