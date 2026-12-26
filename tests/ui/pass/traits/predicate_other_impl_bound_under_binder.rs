//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The bound of the impl for `W<T>` is as in the `fail` test of this name; `U: Model` selects the impl for
// types with a model.

#![allow(unused_variables)]

use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

struct S;

impl Model for S {
    type Ty = S;
}

struct A(i64);

impl Model for A {
    type Ty = A;
}

struct W<T>(T);

trait P {
    type Assoc;
}

impl<'a> P for &'a A {
    type Assoc = &'a i64;
}

trait K {}

struct Pair<'a, B>(&'a i64, B);

impl<'a> K for Pair<'a, &'a i64> {}

trait R<U> {
    #[predicate]
    fn r(x: i64) -> bool;
}

impl<U: Model> R<U> for S {
    #[predicate]
    fn r(x: i64) -> bool {
        true
    }
}

impl<T: Model> R<W<T>> for S
where
    for<'a> &'a T: P,
    for<'a> Pair<'a, <&'a T as P>::Assoc>: K,
{
    #[predicate]
    fn r(x: i64) -> bool {
        false
    }
}

#[requires(true)]
#[ensures(<S as R<U>>::r(x))]
fn g<U: Model>(x: i64) {}

fn main() {
    g::<A>(1);
}
