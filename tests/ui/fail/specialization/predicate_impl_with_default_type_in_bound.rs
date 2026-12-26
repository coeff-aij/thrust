//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The impl for `W<Bare<V>>` has the bound `Bare<V>: A`, which rests on `<D<V> as P>::Assoc`. rustc takes that
// `default` type for `u8` only where `V` is concrete, and `Bare<i64>` then has this impl.

#![feature(specialization)]
#![allow(incomplete_features, unused_variables)]

use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

struct S;

impl Model for S {
    type Ty = S;
}

struct W<T>(T);

impl<T: Model> Model for W<T> {
    type Ty = W<T::Ty>;
}

struct Bare<T>(T);

struct D<T>(T);

trait P {
    type Assoc;
}

impl<T> P for D<T> {
    default type Assoc = u8;
}

trait A {}

impl<V> A for Bare<V> where D<V>: P<Assoc = u8> {}

trait R<T> {
    #[predicate]
    fn p(x: i64) -> bool;
}

impl<T: Model> R<W<T>> for S {
    #[predicate]
    fn p(x: i64) -> bool {
        true
    }
}

impl<V: Model> R<W<Bare<V>>> for S
where
    Bare<V>: A,
{
    #[predicate]
    fn p(x: i64) -> bool {
        false
    }
}

#[requires(true)]
#[ensures(<S as R<W<U>>>::p(x))]
fn g<U>(x: i64) {}

#[requires(!<S as R<W<U>>>::p(x))]
#[ensures(true)]
fn f<U>(x: i64) {
    g::<U>(x);
    assert!(false);
}

fn main() {
    f::<Bare<i64>>(1);
}
