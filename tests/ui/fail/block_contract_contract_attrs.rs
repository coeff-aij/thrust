//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// The contract of a block written as attributes: `#[thrust_macros::ensures(..)]` is the clause
// `ensures(..)`, which names the final value of a `mut` parameter `x` and its value at the
// block's start `old!(x)`. The body adds 2.
use thrust_macros::{block_contract, ensures, requires};

#[requires(x == 0)]
#[ensures(result == 1)]
fn bump(mut x: i64) -> i64 {
    block_contract!(
        #[thrust_macros::ensures(x == old!(x) + 1)]
        |mut x: i64| -> ()
        requires(x == 0),
        {
            x += 2;
        }
    );
    x
}

fn main() {
    assert!(bump(0) == 1);
}
