//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `U` has no bound, and the impl for an `Option` of a type with a model does not hold of every `U`: the one for
// every `I: A` covers `Option<NoModel>`.

use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

struct NoModel(i64);

trait A {}

impl A for Option<NoModel> {}

trait R {
    #[predicate]
    fn q() -> bool;
}

impl<I: A> R for I {
    #[predicate]
    fn q() -> bool {
        false
    }
}

impl<T: Model> R for Option<T> {
    #[predicate]
    fn q() -> bool {
        true
    }
}

#[requires(true)]
#[ensures(<Option<U> as R>::q())]
fn g<U>() {}

#[requires(!<Option<U> as R>::q())]
#[ensures(true)]
fn f<U>() {
    g::<U>();
    assert!(false);
}

fn main() {
    f::<NoModel>();
}
