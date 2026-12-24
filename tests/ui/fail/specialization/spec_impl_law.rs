//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
#![feature(specialization)]
#![allow(incomplete_features)]
use thrust_macros::{ensures, law, predicate, requires};
use thrust_models::Model;
// Fail twin: the law `base_bound` (`x >= 6`) does not hold of the base impl's `base`.
// A spec impl specialized as std specializes its impls (`specialization`):
// `lim` is `default` in the impl for every `W<T>` and overridden where `T: Fast`. A concrete type
// takes the most specialized impl's body; at a type parameter `lim` stays opaque, since an impl
// may override it there, while `base`, which no impl can override, keeps its body.
trait Fast: Model {}

impl Fast for u8 {}

struct W<T>(T);

impl<T> Model for W<T> {
    type Ty = W<T>;
}

trait Lim: Model {
    #[predicate]
    fn lim(x: i64) -> bool;

    #[predicate]
    fn base(x: i64) -> bool;

    #[law]
    #[requires(Self::base(x))]
    #[ensures(x >= 6)]
    fn base_bound(x: i64);
}

impl<T: Model> Lim for W<T> {
    #[predicate]
    default fn lim(x: i64) -> bool {
        x >= 0
    }

    #[predicate]
    fn base(x: i64) -> bool {
        x >= 5
    }

    fn base_bound(x: i64) {}
}

// Takes `base` and its law from the impl it specializes.
impl<T: Model + Fast> Lim for W<T> {
    #[predicate]
    fn lim(x: i64) -> bool {
        x <= -1
    }
}

#[requires(<W<u8> as Lim>::lim(x))]
#[ensures(result <= -1)]
fn fast(x: i64) -> i64 {
    x
}

#[requires(<W<i32> as Lim>::lim(x))]
#[ensures(result >= 0)]
fn slow(x: i64) -> i64 {
    x
}

#[requires(<W<T> as Lim>::base(x))]
#[ensures(result >= 5)]
fn generic_base<T: Model>(x: i64) -> i64 {
    x
}

#[requires(<W<T> as Lim>::lim(x))]
#[ensures(result == x)]
fn generic_lim<T: Model>(x: i64) -> i64 {
    x
}

fn main() {}
