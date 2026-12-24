//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The proof of an inherited law may assume that a trait method without a contract accepts any
// argument. The assumption is checked where a function of the impl is used, as those of the function
// itself are: `Square::sides` does not
// accept 0.

use thrust_macros::{context, ensures, law, pre, predicate, requires};
use thrust_models::Model;

trait Shape {
    fn sides(&self, n: u32) -> u32;
}

#[derive(PartialEq)]
struct Square;

impl Model for Square {
    type Ty = Square;
}

#[context]
impl Shape for Square {
    #[requires(n > 0)]
    #[ensures(true)]
    fn sides(&self, n: u32) -> u32 {
        2
    }
}

trait L: Model {
    #[predicate]
    fn accepts(&self, n: u32) -> bool;

    fn m(&self);

    #[law]
    #[ensures(Self::accepts(x, n))]
    fn accepts_all(x: &Self, n: u32) {}
}

#[derive(PartialEq)]
struct W<T>(T);

impl<T: Model> Model for W<T> {
    type Ty = W<T::Ty>;
}

#[context]
impl<T: Shape + Model> L for W<T> {
    #[requires(true)]
    #[ensures(true)]
    fn m(&self) {}

    #[predicate]
    fn accepts(&self, n: u32) -> bool {
        pre!(<T as Shape>::sides(&self.0, n))
    }
}

#[context]
#[requires(true)]
#[ensures(T::accepts(x, n))]
fn use_law<T: L>(x: &T, n: u32) {}

fn main() {
    let w = W(Square);
    w.m();
    use_law(&w, 0);
    w.0.sides(0);
}
