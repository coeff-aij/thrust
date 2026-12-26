//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The body of `R`'s one impl names `<U as P>::Assoc`, which is `Yes` only where `U` has a model.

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

trait B {
    #[predicate]
    fn b(x: i64) -> bool;
}

impl B for Yes {
    #[predicate]
    fn b(x: i64) -> bool {
        true
    }
}

impl B for No {
    #[predicate]
    fn b(x: i64) -> bool {
        false
    }
}

trait P {
    type Assoc: B + Model;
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
