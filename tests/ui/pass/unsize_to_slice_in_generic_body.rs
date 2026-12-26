//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Coercions in a function with a contract, which is verified once over its type parameters, that make no trait
// object: they make a slice whatever the parameters are, or where the function is used, as
// `&X::Source` to `&X::Target` does at `K`.

#![feature(unsize)]
use std::marker::Unsize;

use thrust_macros::{ensures, requires};
use thrust_models::model::{Int, Seq};
use thrust_models::Model;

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
#[ensures(*result == *a)]
fn of_param<A: Unsize<[i64]> + Model<Ty = Seq<Int>>>(a: &A) -> &[i64] {
    a
}

trait Unsizing {
    type Source: Unsize<Self::Target> + Model<Ty = Seq<Int>>;
    type Target: ?Sized + Model<Ty = Seq<Int>>;
}

struct K;

impl Model for K {
    type Ty = K;
}

impl Unsizing for K {
    type Source = [i64; 2];
    type Target = [i64];
}

#[requires(true)]
#[ensures(*result == *a)]
fn of_projection<X: Unsizing>(a: &X::Source) -> &X::Target {
    a
}

#[requires(true)]
#[ensures(*result == *a)]
fn through_caller<X: Unsizing>(a: &X::Source) -> &X::Target {
    of_projection::<X>(a)
}

fn without_contract<X: Unsizing>(a: &X::Source) -> &X::Target {
    a
}

fn main() {
    let a = [1_i64, 2];
    assert!(of_ref(&a).len() == 2);
    assert!(of_param(&a).len() == 2);
    assert!(of_projection::<K>(&a).len() == 2);
    assert!(through_caller::<K>(&a).len() == 2);
    assert!(without_contract::<K>(&a).len() == 2);
    assert!(of_box(Box::new(a)).len() == 2);
}
