//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

use thrust_macros::requires;
#[requires(true)]
fn check(n: usize) {
    assert!(n + 1 >= 2);
}

fn main() {
    check(0);
    check(5);
}
