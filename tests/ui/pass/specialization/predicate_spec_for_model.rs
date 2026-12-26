//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An impl is specialized for the types with a model, and is the one meant where `U: Model` is written.
// `fail/specialization/predicate_spec_for_model.rs` leaves the bound out.

#![feature(specialization)]
#![allow(incomplete_features)]

use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

trait R {
    #[predicate]
    fn q() -> bool;
}

impl<T> R for T {
    #[predicate]
    default fn q() -> bool {
        false
    }
}

impl<T: Model> R for T {
    #[predicate]
    fn q() -> bool {
        true
    }
}

#[requires(true)]
#[ensures(<U as R>::q())]
fn special<U: Model>() {}

#[requires(<U as R>::q())]
#[ensures(true)]
fn client<U: Model>() {
    special::<U>();
}

fn main() {
    client::<i64>();
}
