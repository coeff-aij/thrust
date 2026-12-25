//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A witness stored through a borrow is chosen for the borrow's current value, in a logic function
// the formula calls.
use thrust_macros::{choose, ghost, logic, proof_assert};
use thrust_models::model::Int;
use thrust_models::{exists, Ghost};

#[logic]
fn next(r: &mut Ghost<Int>) -> Int {
    *r + 1
}

fn main() {
    let mut g: Ghost<Int> = ghost!(0);
    let r = &mut g;
    *r = choose!(|r: &mut Ghost<Int>| -> Int { exists(|n: Int| n == next(r)) });
    proof_assert!(|g: Ghost<Int>| g == 1);
}
