//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `law_blanket_supertrait.rs` where the bound that implies the impl's own `&'a T: L` states it of
// every lifetime.

use thrust_macros::{ensures, law, predicate, requires};
use thrust_models::Model;

trait L {
    #[predicate]
    fn r() -> bool;
    #[predicate]
    fn q() -> bool;

    #[law]
    #[ensures(Self::r() ==> Self::q())]
    fn always() {}
}

trait M: L {}

impl<'a, T: Model> L for &'a T
where
    for<'b> &'b T: M,
{
    #[predicate]
    fn r() -> bool {
        true
    }
    #[predicate]
    fn q() -> bool {
        false
    }
}

impl<'a> M for &'a i64 {}

#[requires(T::r())]
#[ensures(T::q())]
fn by_law<T: L>() {}

fn main() {
    by_law::<&'static i64>();
}
