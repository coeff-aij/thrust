//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// A function that drops a tuple holding a ghost of a `&mut` proves nothing of the final value of the
// borrow, which the caller still writes through.
// Fail twin: an `ensures` that the drop would prove.

use thrust_macros::{ensures, ghost, requires};
use thrust_models::Ghost;

#[requires(true)]
#[ensures(result == h.1 && *(h.0) == !(h.0))]
fn second(h: (Ghost<&mut i64>, i64)) -> i64 {
    h.1
}

fn main() {
    let mut n: i64 = 0;
    let p = &mut n;
    let g: Ghost<&mut i64> = ghost!(|p: &mut i64| -> &mut i64 { p });
    let k = second((g, 5));
    *p = k;
    assert!(n == 5);
}
