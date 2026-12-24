//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// A ghost of a `&mut` in a field of a struct: dropping the struct does not resolve the borrow.
// Fail twin: the value the ghost keeps would be the final one.

use thrust_macros::ghost;
use thrust_models::Ghost;

struct Carrier<'a> {
    old: Ghost<&'a mut i64>,
    k: i64,
}

fn main() {
    let mut n: i64 = 0;
    let p = &mut n;
    let g: Ghost<&mut i64> = ghost!(|p: &mut i64| -> &mut i64 { p });
    *p = 5;
    let c = Carrier { old: g, k: 1 };
    let _k = c.k;
    assert!(n == 7);
}
