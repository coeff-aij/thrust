//@check-pass
//@compile-flags: -C debug-assertions=off
// A ghost value stored through a borrow is made from the borrow's current value.
use thrust_macros::{ghost, proof_assert};
use thrust_models::model::Int;
use thrust_models::Ghost;

fn main() {
    let mut g: Ghost<Int> = ghost!(0);
    let r = &mut g;
    *r = ghost!(|r: &mut Ghost<Int>| -> Int { *r + 1 });
    proof_assert!(|g: Ghost<Int>| g == 1);
}
