//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
use std::cmp::Ordering;
use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;
// The struct's model has no order of its own, so `<` compares through the derived
// `partial_cmp`, which compares the fields in order.
#[derive(PartialEq, PartialOrd)]
struct P {
    a: i64,
    b: i64,
}

impl Model for P {
    type Ty = P;
}

// The derived order compares the fields in order.
impl PartialOrdSpec for P {
    #[predicate]
    fn compares(self, other: Self, ord: Option<Ordering>) -> bool {
        (self.a < other.a && ord == Some(Ordering::Less))
        || (self.a > other.a && ord == Some(Ordering::Greater))
        || (self.a == other.a
            && ((self.b < other.b && ord == Some(Ordering::Less))
                || (self.b == other.b && ord == Some(Ordering::Equal))
                || (self.b > other.b && ord == Some(Ordering::Greater))))
    }

    fn compares_functional(
        a: &Self,
        b: &Self,
        x: Option<Ordering>,
        y: Option<Ordering>,
    ) {
    }
}

#[requires(x == P { a: 1, b: 5 } && y == P { a: 1, b: 5 })]
#[ensures(true)]
fn check(x: P, y: P) {
    assert!(x < y);
}

fn main() {
    check(P { a: 1, b: 5 }, P { a: 1, b: 5 });
}
