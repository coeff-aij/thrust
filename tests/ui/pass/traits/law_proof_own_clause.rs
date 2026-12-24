//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An impl proves a law from its own bounds.

use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::Model;

trait L: Model {
    #[predicate]
    fn r(self) -> bool;

    #[law]
    #[ensures(Self::r(*x))]
    fn always(x: &Self) {}
}

struct B<T>(T);

impl<T: Model> Model for B<T> {
    type Ty = B<T::Ty>;
}

impl<T: Model> L for B<T> {
    #[predicate]
    fn r(self) -> bool {
        true
    }

    #[law]
    fn always(x: &Self) {}
}

#[context]
#[requires(true)]
#[ensures(T::r(*x))]
fn f<T: L>(x: &T) {}

fn main() {
    f(&B(1i64));
}
