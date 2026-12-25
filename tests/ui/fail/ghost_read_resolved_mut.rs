//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A ghost keeps a `&mut` after its last use and a call: the borrow was resolved at its last use,
// so its final value, which `is_five` reads, is the current value written then, and the lender holds it right after;
// the ghost read neither delays nor changes the resolution. Here that value is `6`, not the `5`
// `is_five` requires.
use thrust_macros::{ensures, ghost, requires};
use thrust_models::Ghost;

#[requires(!g == 5)]
#[ensures(true)]
fn is_five(g: Ghost<&mut i64>) {}

#[requires(true)]
#[ensures(result == x)]
fn id(x: i64) -> i64 {
    x
}

#[requires(true)]
#[ensures(result == 6)]
fn resolved() -> i64 {
    let mut a: i64 = 0;
    let r = &mut a;
    *r = 6;
    let z = id(0);
    let g = ghost!(|r: &mut i64| -> &mut i64 { r });
    is_five(g);
    a
}

fn main() {
    resolved();
}
