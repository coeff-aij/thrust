//@no-rustfix
//@compile-flags: -C debug-assertions=off
// Two borrows are equal only if their final values are: `r` would end as `1` exactly if it ends as `0`.
use thrust_macros::ghost;
use thrust_models::model::Int;
use thrust_models::Ghost;

fn main() {
    let mut g: Ghost<Int> = ghost!(0);
    let mut h: Ghost<Int> = ghost!(0);
    let r = &mut g;
    let s = &mut h;
    *s = ghost!(0);
    *r = ghost!(|r: &mut Ghost<Int>, s: &mut Ghost<Int>| -> Int { if r == s { 1 } else { 0 } }); //~ ERROR: this `ghost!` reads the final value of a `&mut`
    assert!(false);
}
