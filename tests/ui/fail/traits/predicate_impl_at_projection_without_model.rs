//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `B` has one impl, but the type it is asked for, `<U as P>::Assoc`, is `Yes` only where `U` has a model.

#![allow(unused_variables)]

use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

struct S;

impl Model for S {
    type Ty = S;
}

struct NoModel(i64);

struct Yes;

impl Model for Yes {
    type Ty = Yes;
}

struct No;

impl Model for No {
    type Ty = No;
}

trait C {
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

trait B {
    #[predicate]
    fn b(x: i64) -> bool;
}

impl<Y: C> B for Y {
    #[predicate]
    fn b(x: i64) -> bool {
        <Y as C>::c(x)
    }
}

trait P {
    type Assoc: C + Model;
}

impl<U: Model> P for U {
    type Assoc = Yes;
}

impl P for NoModel {
    type Assoc = No;
}

trait R<U> {
    #[predicate]
    fn q(x: i64) -> bool;
}

impl<U: P> R<U> for S {
    #[predicate]
    fn q(x: i64) -> bool {
        <<U as P>::Assoc as B>::b(x)
    }
}

#[requires(true)]
#[ensures(<S as R<U>>::q(x))]
fn g<U>(x: i64) {}

#[requires(!<S as R<U>>::q(x))]
#[ensures(true)]
fn f<U>(x: i64) {
    g::<U>(x);
    assert!(false);
}

fn main() {
    f::<NoModel>(1);
}
