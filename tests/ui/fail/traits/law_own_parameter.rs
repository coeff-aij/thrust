//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A use of a law has the trait's arguments and none for a parameter of the law's own.

use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::Model;

trait L<U: Model>: Model {
    #[predicate]
    fn r(self) -> bool;

    #[law]
    #[ensures(Self::r(*x))]
    fn always<V: Model>(x: &Self, u: &V) {} //~ ERROR: the generic parameter `V` of its own
}

impl<U: Model> L<U> for i64 {
    #[predicate]
    fn r(self) -> bool {
        true
    }
}

#[context]
#[requires(true)]
#[ensures(T::r(*x))]
fn f<U: Model, T: L<U>>(x: &T, u: &U) {}

fn main() {
    f(&1i64, &true);
}
