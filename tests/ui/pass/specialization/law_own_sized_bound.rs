//@check-pass
//@compile-flags: -C debug-assertions=off -A incomplete_features -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Where impls are specialized, a law of a sized `U` need not hold of an unsized one, so the bound is
// stated on the trait, whose every use checks it.

#![feature(specialization)]

use thrust_macros::{ensures, law, predicate, requires};
use thrust_models::Model;

trait R {
    #[predicate]
    fn q() -> bool;
}

impl<T: ?Sized> R for T {
    #[predicate]
    default fn q() -> bool {
        false
    }
}

impl<T> R for T {
    #[predicate]
    fn q() -> bool {
        true
    }
}

trait L<U>: Model {
    #[predicate]
    fn r(self) -> bool;

    #[law]
    #[ensures(<U as R>::q())]
    fn always(a: &Self) {}
}

struct B;

impl Model for B {
    type Ty = B;
}

impl<U> L<U> for B {
    #[predicate]
    fn r(self) -> bool {
        true
    }
}

#[requires(<T as L<U>>::r(*t))]
#[ensures(<U as R>::q())]
fn f<U, T: L<U>>(t: &T) {}

fn main() {
    f::<i64, B>(&B);
}
