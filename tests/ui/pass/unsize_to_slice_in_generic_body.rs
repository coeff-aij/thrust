//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The coercions of a body verified once over its type parameters that make a slice whatever the parameters are:
// of a reference, of a `Box`, of the last field of a struct beside one that may hold a trait object, and of a
// parameter that only an array can stand for.

#![feature(unsize)]
use std::marker::Unsize;

use thrust_macros::{ensures, requires};
use thrust_models::model::{Int, Seq};
use thrust_models::Model;

struct W<U, T: ?Sized> {
    u: U,
    t: T,
}

#[requires(true)]
#[ensures(*result == *a)]
fn of_ref<T: Model, const N: usize>(a: &[T; N]) -> &[T] {
    a
}

#[requires(true)]
#[ensures(*result == *a)]
fn of_box<T: Model, const N: usize>(a: Box<[T; N]>) -> Box<[T]> {
    a
}

#[requires(true)]
#[ensures(result == 2)]
fn of_last_field<U: Model, T: Model>(u: U, t: [T; 2]) -> usize {
    let w = W { u, t };
    let w: &W<U, [T]> = &w;
    w.t.len()
}

#[requires(true)]
#[ensures(*result == *a)]
fn of_param<A: Unsize<[i64]> + Model<Ty = Seq<Int>>>(a: &A) -> &[i64] {
    a
}

fn main() {
    let a = [1_i64, 2];
    assert!(of_ref(&a).len() == 2);
    assert!(of_param(&a).len() == 2);
    assert!(of_box(Box::new(a)).len() == 2);
    assert!(of_last_field(true, [1_i64, 2]) == 2);
}
