//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// The contract of a block written as attributes on the call: `#[ensures(..)]` is the clause
// `ensures(..)`, which names the final value of a `mut` parameter `x` and its value at the
// block's start `old!(x)`: the body adds 2.
use thrust_macros::{ensures, requires};

#[requires(x == 0)]
#[ensures(result == 1)]
fn bump(mut x: i64) -> i64 {
    #[requires(x == 0)]
    #[ensures(x == old!(x) + 1)]
    thrust_macros::block_contract!(|mut x: i64| {
        x += 2;
    });
    x
}

fn main() {
    assert!(bump(0) == 1);
}
