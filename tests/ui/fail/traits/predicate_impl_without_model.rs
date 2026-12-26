//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `U` has no bound, and the impl for types with a model does not hold of every `U`: `NoModel` has an impl
// of its own.

use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

struct S;

impl Model for S {
    type Ty = S;
}

struct NoModel(i64);

trait R<U> {
    #[predicate]
    fn q() -> bool;
}

impl<U: Model> R<U> for S {
    #[predicate]
    fn q() -> bool {
        true
    }
}

impl R<NoModel> for S {
    #[predicate]
    fn q() -> bool {
        false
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

fn main() {
    f::<NoModel>();
}
