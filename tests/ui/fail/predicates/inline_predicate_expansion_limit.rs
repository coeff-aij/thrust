//@compile-flags: -Adead_code -C debug-assertions=off

// Each predicate calls the one below twice, so the expanded `ensures` of `f` holds 2048 copies of
// `p0`'s body; Thrust stops at its limit of 1000 expansions instead of building it.
use thrust_macros::{ensures, predicate};

#[predicate(inline)]
fn p0(x: i64) -> bool {
    x > 0
}

#[predicate(inline)]
fn p1(x: i64) -> bool {
    p0(x) && p0(x + 1) //~ ERROR: the formula expands inline predicates more than 1000 times
}

#[predicate(inline)]
fn p2(x: i64) -> bool {
    p1(x) && p1(x + 1)
}

#[predicate(inline)]
fn p3(x: i64) -> bool {
    p2(x) && p2(x + 1)
}

#[predicate(inline)]
fn p4(x: i64) -> bool {
    p3(x) && p3(x + 1)
}

#[predicate(inline)]
fn p5(x: i64) -> bool {
    p4(x) && p4(x + 1)
}

#[predicate(inline)]
fn p6(x: i64) -> bool {
    p5(x) && p5(x + 1)
}

#[predicate(inline)]
fn p7(x: i64) -> bool {
    p6(x) && p6(x + 1)
}

#[predicate(inline)]
fn p8(x: i64) -> bool {
    p7(x) && p7(x + 1)
}

#[predicate(inline)]
fn p9(x: i64) -> bool {
    p8(x) && p8(x + 1)
}

#[predicate(inline)]
fn p10(x: i64) -> bool {
    p9(x) && p9(x + 1)
}

#[ensures(p10(x))]
fn f(x: i64) {}

fn main() {}
