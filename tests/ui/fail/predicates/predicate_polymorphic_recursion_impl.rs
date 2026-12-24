//@compile-flags: -Adead_code -C debug-assertions=off

// An impl predicate that calls itself at a larger self type would be defined at ever new
// instances.
use thrust_macros::{ensures, predicate};
use thrust_models::Model;

trait Tr: Model {
    #[predicate]
    fn a(x: i64) -> bool;
}

struct W<T>(T);

impl<T: Model> Model for W<T> {
    type Ty = W<T::Ty>;
}

impl Tr for i64 {
    #[predicate]
    fn a(x: i64) -> bool {
        x == 0
    }
}

impl<T: Tr> Tr for W<T> {
    #[predicate] //~ ERROR: a predicate or logic function calls itself at growing type arguments
    fn a(x: i64) -> bool {
        x == 0 || <W<W<T>> as Tr>::a(x - 1)
    }
}

#[ensures(<W<i64> as Tr>::a(x))]
fn f(x: i64) {}

fn main() {}
