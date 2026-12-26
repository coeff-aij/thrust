//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An impl is specialized for the types with a model. `U` need not have one, so `q` at `U` may be either
// impl's, and `special` cannot promise the specialized one's. At `NoModel` it is false, where `client`
// would panic.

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
fn special<U>() {}

#[requires(!<U as R>::q())]
#[ensures(true)]
fn client<U>() {
    special::<U>();
    assert!(false);
}

struct NoModel(i64);

fn main() {
    client::<NoModel>();
}
