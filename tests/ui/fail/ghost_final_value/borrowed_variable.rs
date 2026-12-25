//@no-rustfix
//@compile-flags: -C debug-assertions=off
// The value of a borrowed variable is the final value of the borrow: stored through the borrow, a
// ghost made of it would define that value by itself.
use thrust_macros::{choose, ghost};
use thrust_models::model::Int;
use thrust_models::{exists, Ghost};

fn replaced() {
    let mut g: Ghost<Int> = ghost!(0);
    let old = std::mem::replace(&mut g, ghost!(|g: Ghost<Int>| -> Int { g + 1 })); //~ ERROR: reads `g` while it is mutably borrowed
    assert!(false);
}

fn chosen() {
    let mut g: Ghost<Int> = ghost!(0);
    let r = &mut g;
    *r = choose!(|g: Ghost<Int>| -> Int { exists(|n: Int| n == g + 1) }); //~ ERROR: reads `g` while it is mutably borrowed
    assert!(false);
}

fn main() {
    replaced();
    chosen();
}
