//@compile-flags: -Adead_code -Aunused -C debug-assertions=false

// A `&mut` inside a `Box` is one a law could write through, though `Box` keeps its argument
// behind a raw pointer.

use thrust_macros::{ensures, law};
use thrust_models::Model;

trait L: Model {
    #[thrust_macros::predicate]
    fn p(self) -> bool;

    #[law]
    #[ensures(Self::p(!*b))]
    fn l(b: Box<&mut Self>); //~ ERROR: a law cannot take or return a `&mut`
}

fn main() {}
