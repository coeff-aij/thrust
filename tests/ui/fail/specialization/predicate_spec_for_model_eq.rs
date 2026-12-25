//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `predicate_spec_for_model.rs` with the impl for types whose model has `==`: assumed as well, it would
// select that impl, and `f` runs at a type whose model has none.

#![feature(specialization)]
#![allow(incomplete_features)]

use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

struct S;

impl Model for S {
    type Ty = S;
}

trait R<U> {
    #[predicate]
    fn q() -> bool;
}

impl<U: Model> R<U> for S {
    #[predicate]
    default fn q() -> bool {
        false
    }
}

impl<U: Model> R<U> for S
where
    U::Ty: PartialEq,
{
    #[predicate]
    fn q() -> bool {
        true
    }
}

#[requires(true)]
#[ensures(<S as R<U>>::q())]
fn g<U>() {}

#[requires(!<S as R<U>>::q())]
#[ensures(true)]
fn f<U>() {
    g::<U>();
    assert!(false);
}

struct NoEq(i64);

impl Model for NoEq {
    type Ty = NoEq;
}

fn main() {
    f::<NoEq>();
}
