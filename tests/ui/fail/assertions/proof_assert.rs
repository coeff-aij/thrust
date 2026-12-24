//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

use thrust_macros::{ensures, proof_assert, requires};
#[requires(0 <= x && x <= y)]
#[ensures(result >= 0)]
fn diff(x: i64, y: i64) -> i64 {
    proof_assert!(|x: i64, y: i64| y - x >= 0);
    y - x
}

#[requires(true)]
#[ensures(!p == 3)]
fn set(p: &mut i64) {
    *p = 3;
    proof_assert!(|p: &mut i64| *p == 4);
}

fn main() {
    let mut a = 0;
    set(&mut a);
    assert!(diff(1, a) >= 0);
}
