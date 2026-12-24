//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A ghost term reads a variable after its last use: in the same block, and after a call, which
// ends the block. Its value is the one the variable had at its last use; after the call that is
// `6`, not the `5` `is_five` requires.
use thrust_macros::{ensures, ghost, requires};
use thrust_models::Ghost;

#[requires(g == 5)]
#[ensures(true)]
fn is_five(g: Ghost<i64>) {}

#[requires(true)]
#[ensures(result == x)]
fn id(x: i64) -> i64 {
    x
}

#[requires(x == 5)]
#[ensures(true)]
fn same_block(x: i64) {
    let y = x + 1;
    let g = ghost!(|x: i64| -> i64 { x });
    is_five(g);
}

#[requires(x == 6)]
#[ensures(true)]
fn across_call(x: i64) {
    let y = id(x);
    let g = ghost!(|x: i64| -> i64 { x });
    is_five(g);
}

fn main() {
    same_block(5);
    across_call(6);
}
