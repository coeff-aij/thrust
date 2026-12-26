//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `R` has one impl, but its argument `<T as P>::Assoc` is `Yes` only where `T` has a model.

#![feature(specialization)]
#![allow(incomplete_features, unused_variables)]

use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

trait Z: Model {
    #[predicate]
    fn z(x: i64) -> bool;

    #[requires(Self::z(x))]
    #[ensures(true)]
    fn run(x: i64);
}

struct Yes;

impl Model for Yes {
    type Ty = Yes;
}

struct No;

impl Model for No {
    type Ty = No;
}

impl Z for Yes {
    #[predicate]
    fn z(x: i64) -> bool {
        true
    }

    #[requires(true)]
    #[ensures(true)]
    fn run(x: i64) {}
}

impl Z for No {
    #[predicate]
    fn z(x: i64) -> bool {
        false
    }

    fn run(x: i64) {
        assert!(false);
    }
}

trait P {
    type Assoc: Z;
}

impl<T> P for T {
    default type Assoc = No;
}

impl<T: Model> P for T {
    type Assoc = Yes;
}

struct NoModel(i64);

trait Q {}

impl<T: Model> Q for T {}

impl Q for NoModel {}

struct S;

impl Model for S {
    type Ty = S;
}

trait R<T, B> {
    #[predicate]
    fn p(x: i64) -> bool;
}

impl<T: Q, B: Z> R<T, B> for S {
    #[predicate]
    fn p(x: i64) -> bool {
        B::z(x)
    }
}

#[requires(<S as R<U, B>>::p(x))]
#[ensures(B::z(x))]
fn f<U, B: Z>(x: i64) {}

#[requires(true)]
#[ensures(true)]
fn g<T>(x: i64) {
    f::<T, <T as P>::Assoc>(x);
    <<T as P>::Assoc as Z>::run(x);
}

fn main() {
    g::<NoModel>(1);
}
