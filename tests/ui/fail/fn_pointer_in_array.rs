//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// The pointer in an array is known by its type, which has no precondition, so `show`, which has one,
// cannot be put there.
use thrust_macros::{ensures, requires};

#[requires(x > 0)]
#[ensures(true)]
fn show(x: i64) {
    assert!(x > 0);
}

fn main() {
    let [f] = [show as fn(i64)];
    f(-1);
}
