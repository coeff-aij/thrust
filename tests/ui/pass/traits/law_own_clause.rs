//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A law is assumed wherever its trait is implemented, so what its proof needs of `U` is said by the
// impl or the trait, not by the law. `Self: Sized` and the `Model` clauses that `context` adds for
// the `proof_assert!` say nothing that a use would have to check.

use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::Model;

trait R: Model {
    #[predicate]
    fn q(self) -> bool;

    #[law]
    #[ensures(Self::q(*x))]
    fn holds(x: &Self) {}
}

impl R for i64 {
    #[predicate]
    fn q(self) -> bool {
        true
    }
}

#[context]
trait L<U: Model>: Model {
    #[predicate]
    fn r(self, x: U) -> bool;

    #[law]
    #[ensures(Self::r(*a, *x))]
    fn always(a: &Self, x: &U)
    where
        Self: Sized,
    {
        thrust_macros::proof_assert!(Self::r(*a, *x));
    }
}

struct B<T>(T);

impl<T: Model> Model for B<T> {
    type Ty = B<T::Ty>;
}

#[context]
impl<U: R> L<U> for B<U> {
    #[predicate]
    fn r(self, x: U) -> bool {
        U::q(x)
    }
}

#[context]
#[requires(true)]
#[ensures(T::r(*t, *x))]
fn f<U: Model, T: L<U>>(t: &T, x: &U) {}

fn main() {
    f(&B(1i64), &2);
}
