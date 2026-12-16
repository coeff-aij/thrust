//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

use thrust_macros::{ensures, predicate, requires};
#[predicate]
fn positive(x: i32) -> bool {
    x > 0
}

#[requires(positive(x) == positive(y))]
#[ensures(if positive(x) { positive(result) } else { !positive(result) })]
fn larger(x: i32, y: i32) -> i32 {
    if x > y {
        x
    } else {
        y
    }
}

fn main() {
    assert!(larger(1, -2) > 0);
}
