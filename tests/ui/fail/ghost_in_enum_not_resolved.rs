//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// A ghost of a `&mut` next to a `&mut` in the payload of an enum: dropping the enum resolves the
// `&mut` and not the ghost.
// Fail twin: the value the ghost keeps would be the final one.

use thrust_macros::ghost;
use thrust_models::Ghost;

fn main() {
    let mut m: i64 = 1;
    let mut n: i64 = 0;
    let p = &mut n;
    let g: Ghost<&mut i64> = ghost!(|p: &mut i64| -> &mut i64 { p });
    *p = 5;
    let _h = Some((g, &mut m));
    assert!(n == 7);
    assert!(m == 1);
}
