//@check-pass
//@compile-flags: -C debug-assertions=off
// A ghost term may compare the current values of two borrows.
use thrust_macros::{ghost, proof_assert};
use thrust_models::model::Int;
use thrust_models::Ghost;

fn main() {
    let mut g: Ghost<Int> = ghost!(0);
    let mut h: Ghost<Int> = ghost!(0);
    let r = &mut g;
    let s = &mut h;
    *s = ghost!(0);
    *r = ghost!(|r: &mut Ghost<Int>, s: &mut Ghost<Int>| -> Int { if *r == *s { 1 } else { 0 } });
    proof_assert!(|g: Ghost<Int>| g == 1);
}
