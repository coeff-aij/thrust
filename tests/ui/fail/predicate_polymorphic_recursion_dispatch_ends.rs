//@compile-flags: -Adead_code -C debug-assertions=off

// Growth that trait dispatch ends after a few steps is refused although it terminates: the impl
// for `Option<T>` calls `T`'s, whose impl for `i64` calls the one for `Option<Option<i64>>`, which
// calls the impl for `Option<i64>` that calls nothing. The second instance of the impl for
// `Option<T>` contains the first one's type argument.
use thrust_macros::{ensures, predicate};
use thrust_models::Model;

trait Tr: Model {
    #[predicate]
    fn a(x: i64) -> bool;
}

trait Tr2: Model {
    #[predicate]
    fn b(x: i64) -> bool;
}

impl<T: Tr2> Tr for Option<T> {
    #[predicate] //~ ERROR: a predicate or logic function calls itself at growing type arguments
    fn a(x: i64) -> bool {
        <T as Tr2>::b(x)
    }
}

impl Tr2 for i64 {
    #[predicate]
    fn b(x: i64) -> bool {
        <Option<Option<i64>> as Tr>::a(x)
    }
}

impl Tr2 for Option<i64> {
    #[predicate]
    fn b(x: i64) -> bool {
        x >= 0
    }
}

#[ensures(<Option<i64> as Tr>::a(x))]
fn f(x: i64) {}

fn main() {}
