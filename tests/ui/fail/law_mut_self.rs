//@compile-flags: -Adead_code -Aunused -C debug-assertions=false

// The `&mut` can come through `Self`: a law taking `a: Self` in an impl for `&mut i64` could
// write through `a`, so the impl is rejected although the trait names no `&mut`.

use thrust_macros::{ensures, law, predicate};
use thrust_models::Model;

trait P: Model + Sized {
    #[predicate]
    fn p(self) -> bool;

    #[law]
    #[ensures(Self::p(a))]
    fn l(a: Self);
}

impl<'x> P for &'x mut i64 {
    #[predicate]
    fn p(self) -> bool {
        !self == 7
    }

    fn l(a: &'x mut i64) { //~ ERROR: a law cannot take or return a `&mut`
        *a = 7;
    }
}

fn main() {}
