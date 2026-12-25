//@no-rustfix
//@compile-flags: -C debug-assertions=off
// A witness stored through a borrow is not chosen for the borrow's final value, in a logic function
// the formula calls.
use thrust_macros::{choose, ghost, logic};
use thrust_models::model::Int;
use thrust_models::{exists, Ghost};

#[logic]
fn next(r: &mut Ghost<Int>) -> Int {
    !r + 1
}

fn main() {
    let mut g: Ghost<Int> = ghost!(0);
    let r = &mut g;
    *r = choose!(|r: &mut Ghost<Int>| -> Int { exists(|n: Int| n == next(r)) }); //~ ERROR: this `choose!` reads the final value of a `&mut`
    assert!(false);
}
