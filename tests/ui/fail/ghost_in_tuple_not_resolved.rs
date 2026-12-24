//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// A ghost of a `&mut` in a tuple: dropping the tuple does not resolve the borrow, whose final value
// is the one written after the ghost was taken.
// Fail twin: the value the ghost keeps would be the final one.

use thrust_macros::ghost;
use thrust_models::Ghost;

fn main() {
    let mut n: i64 = 0;
    let p = &mut n;
    let g: Ghost<&mut i64> = ghost!(|p: &mut i64| -> &mut i64 { p });
    *p = 5;
    let _h = (g, 1i64);
    assert!(n == 7);
}
