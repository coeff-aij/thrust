//@no-rustfix
//@compile-flags: -C debug-assertions=off
// The value stored through the borrow would make the borrow's final value one more than itself.
use thrust_macros::ghost;
use thrust_models::model::Int;
use thrust_models::Ghost;

fn main() {
    let mut g: Ghost<Int> = ghost!(0);
    let r = &mut g;
    *r = ghost!(|r: &mut Ghost<Int>| -> Int { !r + 1 }); //~ ERROR: this `ghost!` reads the final value of a `&mut`
    assert!(false);
}
