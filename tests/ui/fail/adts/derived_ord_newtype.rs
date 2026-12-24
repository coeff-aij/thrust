//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
use std::cmp::Ordering;
use thrust_macros::{ensures, predicate, requires};
use thrust_models::{Model, model::UInt};
// The derived `PartialOrd` / `Ord` of a newtype over an integer call the integer's
// `partial_cmp` / `cmp`; their specifications in std.rs carry the order through.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Align {
    pow2: u8,
}

impl Model for Align {
    type Ty = UInt;
}

impl PartialOrdSpec for Align {
    #[predicate]
    fn compares(self, other: Self, ord: Option<Ordering>) -> bool {
        u8::compares(self, other, ord)
    }

    fn compares_functional(
        a: &Self,
        b: &Self,
        x: Option<Ordering>,
        y: Option<Ordering>,
    ) {
    }
}

#[requires(true)]
#[ensures(result == (a < b))]
fn lt(a: Align, b: Align) -> bool {
    a < b
}

#[requires(true)]
#[ensures((a <= b) == (result == Ordering::Less))]
fn cmp(a: Align, b: Align) -> Ordering {
    a.cmp(&b)
}

fn main() {
    assert!(lt(Align { pow2: 1 }, Align { pow2: 2 }));
    let _ = cmp(Align { pow2: 2 }, Align { pow2: 1 });
}
