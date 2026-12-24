//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// A ghost of a `&mut` among the captures of a closure: dropping the closure does not resolve the
// borrow.
// Fail twin: the value the ghost keeps would be the final one.

use thrust_macros::ghost;
use thrust_models::Ghost;

fn main() {
    let mut n: i64 = 0;
    let p = &mut n;
    let g: Ghost<&mut i64> = ghost!(|p: &mut i64| -> &mut i64 { p });
    *p = 5;
    let f = move || {
        let _h = g;
    };
    f();
    assert!(n == 7);
}
