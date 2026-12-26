//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// As `law_of_impl_needing_model_blanket.rs`, with `T` a parameter of the trait.

#![allow(unused_variables)]

use thrust_macros::{ensures, law, lemma, predicate, requires};
use thrust_models::Model;

trait L<T> {
    #[predicate]
    fn r(x: i64) -> bool;

    #[predicate]
    fn q(x: i64) -> bool;

    #[law]
    #[ensures(Self::r(x) ==> Self::q(x))]
    fn always(x: i64) {}
}

struct S;

impl Model for S {
    type Ty = S;
}

struct NoModel(i64);

impl<T: Model> L<T> for S {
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
#[ensures(<S as L<T>>::r(x) ==> <S as L<T>>::q(x))]
fn foo<T>(x: i64) {}

impl L<NoModel> for S {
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

#[requires(<U as L<T>>::r(x))]
#[ensures(<U as L<T>>::q(x))]
fn client<U: L<T>, T>(x: i64) {}

fn main() {
    client::<S, NoModel>(1);
    assert!(false);
}
