//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

use thrust_macros::requires;
#[requires(n >= 0)]
fn pred(n: usize) -> usize {
    n - 1
}

fn main() {
    pred(1);
}
