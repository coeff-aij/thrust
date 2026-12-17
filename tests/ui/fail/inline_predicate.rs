//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off

// A call of an inline predicate stands for its body at the call's arguments.
use thrust_macros::{ensures, predicate, requires};

#[predicate(inline)]
fn between(lo: i64, x: i64, hi: i64) -> bool {
    lo <= x && x <= hi
}

#[requires(between(lo, x, hi))]
#[ensures(between(lo, result, hi) && result > x)]
fn step_up(lo: i64, x: i64, hi: i64) -> i64 {
    if x < hi {
        x + 1
    } else {
        x
    }
}

fn main() {
    assert!(step_up(0, 3, 10) >= 3);
}
