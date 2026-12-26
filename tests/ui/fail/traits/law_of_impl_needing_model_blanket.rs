//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `T` has no bound, so it is not known which impl `<T as L>` is, and no bound says that there is one: `foo`
// proves nothing of it by the law. Taken there, the law would prove itself at `NoModel`.

#![allow(unused_variables)]

use thrust_macros::{ensures, law, lemma, predicate, requires};
use thrust_models::Model;

trait L {
    #[predicate]
    fn r(x: i64) -> bool;

    #[predicate]
    fn q(x: i64) -> bool;

    #[law]
    #[ensures(Self::r(x) ==> Self::q(x))]
    fn always(x: i64) {}
}

struct NoModel(i64);

impl<T: Model> L for T {
    #[predicate]
    fn r(x: i64) -> bool {
        true
    }

    #[predicate]
    fn q(x: i64) -> bool {
        true
    }
}

#[lemma]
#[requires(true)]
#[ensures(<T as L>::r(x) ==> <T as L>::q(x))]
fn foo<T>(x: i64) {}

impl L for NoModel {
    #[predicate]
    fn r(x: i64) -> bool {
        true
    }

    #[predicate]
    fn q(x: i64) -> bool {
        false
    }

    #[law]
    fn always(x: i64) {
        foo::<NoModel>(x)
    }
}

#[requires(U::r(x))]
#[ensures(U::q(x))]
fn client<U: L>(x: i64) {}

fn main() {
    client::<NoModel>(1);
    assert!(false);
}
