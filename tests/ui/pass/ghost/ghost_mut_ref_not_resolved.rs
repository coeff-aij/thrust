//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A ghost of a `&mut` is a snapshot: its death does not resolve the borrow, which the function
// still writes through.

use thrust_macros::{ensures, ghost, requires};
#[requires(true)]
#[ensures(!x == *x + 1)]
fn bump(x: &mut i64) {
    let _g = ghost!(|x: &mut i64| -> &mut i64 { x });
    *x += 1;
}

fn main() {
    let mut a = 0;
    bump(&mut a);
    assert!(a == 1);
}
