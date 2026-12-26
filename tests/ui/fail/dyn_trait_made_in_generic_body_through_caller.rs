//@error-in-other-file: makes a trait object by a coercion
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The coercion is in a function that a generic function calls at its own type parameter, so what it makes is
// known only where that one is used.

#![feature(unsize)]
use std::marker::Unsize;

use thrust_macros::{ensures, requires};
use thrust_models::Model;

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

impl Model for dyn Tr {
    type Ty = ();
}

struct S;

impl Model for S {
    type Ty = ();
}

impl Tr for S {
    fn m(&self) -> i64 {
        2
    }
}

trait Unsizing {
    type Source: Unsize<Self::Target> + Model<Ty = ()>;
    type Target: ?Sized + Model<Ty = ()>;
}

struct K;

impl Model for K {
    type Ty = K;
}

impl Unsizing for K {
    type Source = S;
    type Target = dyn Tr;
}

#[requires(true)]
#[ensures(true)]
fn coerce<X: Unsizing>(value: &X::Source) -> &X::Target {
    value
}

#[requires(true)]
#[ensures(true)]
fn through_caller<X: Unsizing>(value: &X::Source) -> &X::Target {
    coerce::<X>(value)
}

fn main() {
    let d: &dyn Tr = through_caller::<K>(&S);
    assert!(d.m() == 1);
}
