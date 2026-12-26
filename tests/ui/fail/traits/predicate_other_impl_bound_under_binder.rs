//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The impl for `W<T>` has a bound under a `for` with a projection that depends on the bound lifetime. It
// applies at `W<A>`, so `<S as R<U>>::r` stays open for a `U` without a model.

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
fn g<U>(x: i64) {}

#[requires(!<S as R<U>>::r(x))]
#[ensures(true)]
fn f<U>(x: i64) {
    g::<U>(x);
    assert!(false);
}

fn main() {
    f::<W<A>>(1);
}
