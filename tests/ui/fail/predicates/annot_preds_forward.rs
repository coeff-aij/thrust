//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off

use thrust_macros::{ensures, predicate, requires};
#[predicate]
fn positive(x: i64) -> bool {
    nonnegative(x) && nonzero(x)
}

#[predicate]
fn nonnegative(x: i64) -> bool {
    !negative(x)
}

#[predicate]
fn nonzero(x: i64) -> bool {
    x != 0
}

#[predicate]
fn negative(x: i64) -> bool {
    x < 0
}

#[requires(positive(x))]
#[ensures(result > 1)]
fn identity(x: i64) -> i64 {
    x
}

fn main() {
    identity(1);
}
