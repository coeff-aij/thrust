//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The trait object's argument, under its `for<'a>`, is `Yes` only where `U` has a model.

#![allow(unused_variables)]

use std::marker::PhantomData;
use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

struct NoModel(i64);

struct Yes;

impl Model for Yes {
    type Ty = Yes;
}

struct No;

impl Model for No {
    type Ty = No;
}

struct Of<F: ?Sized>(PhantomData<F>);

impl<F: ?Sized> Model for Of<F> {
    type Ty = Of<F>;
}

trait C: Model {
    #[predicate]
    fn c(x: i64) -> bool;
}

impl C for Yes {
    #[predicate]
    fn c(x: i64) -> bool {
        true
    }
}

impl C for No {
    #[predicate]
    fn c(x: i64) -> bool {
        false
    }
}

trait P {
    type Assoc: C;
}

impl<U: Model> P for &U {
    type Assoc = Yes;
}

impl P for &NoModel {
    type Assoc = No;
}

trait B {
    #[predicate]
    fn b(x: i64) -> bool;
}

impl<Y: C> B for Of<dyn Fn(Y)> {
    #[predicate]
    fn b(x: i64) -> bool {
        <Y as C>::c(x)
    }
}

#[predicate]
fn at<U>(x: i64) -> bool
where
    for<'a> &'a U: P,
{
    <Of<dyn for<'a> Fn(<&'a U as P>::Assoc)> as B>::b(x)
}

#[requires(true)]
#[ensures(at::<U>(x))]
fn g<U>(x: i64) {}

#[requires(!at::<U>(x))]
#[ensures(true)]
fn f<U>(x: i64) {
    g::<U>(x);
    assert!(false);
}

fn main() {
    f::<NoModel>(1);
}
