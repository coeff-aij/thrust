//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Neither impl is selected without assuming a model of `T`, which both need. Assumed of `U` too, it would
// select the impl for a `U` with a model, and `f` runs at one without.

#![feature(specialization)]
#![allow(incomplete_features)]

use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

struct S;

impl Model for S {
    type Ty = S;
}

trait R<T, U> {
    #[predicate]
    fn q() -> bool;
}

impl<T: Model, U> R<T, U> for S {
    #[predicate]
    default fn q() -> bool {
        false
    }
}

impl<T: Model, U: Model> R<T, U> for S {
    #[predicate]
    fn q() -> bool {
        true
    }
}

#[requires(true)]
#[ensures(<S as R<T, U>>::q())]
fn g<T, U>() {}

#[requires(!<S as R<T, U>>::q())]
#[ensures(true)]
fn f<T, U>() {
    g::<T, U>();
    assert!(false);
}

struct NoModel(i64);

fn main() {
    f::<i64, NoModel>();
}
