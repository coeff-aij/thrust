//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off

// The same predicate at several type arguments that do not grow: two instances in one formula,
// and an impl predicate that calls itself at a smaller self type.
use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

#[predicate]
fn p<T>(x: i64) -> bool {
    x >= 0
}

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
    #[predicate]
    fn a(x: i64) -> bool {
        x >= 0 && <T as Tr>::a(x)
    }
}

#[requires(x == 0)]
#[ensures(p::<i64>(x) && p::<u8>(x) && <W<W<i64>> as Tr>::a(x))]
fn f(x: i64) {}

fn main() {
    f(0);
}
