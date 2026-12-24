//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A ghost term reads `x` after an inner block shadowed it and a call ended that block: the name
// resolves by scope, as Rust's shadowing does, to the outer `x`, which is `5`.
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

#[requires(true)]
#[ensures(true)]
fn shadow() {
    let x: i64 = 5;
    let y = {
        let x: i64 = 6;
        id(x)
    };
    let z = id(y);
    let g = ghost!(|x: i64| -> i64 { x });
    is_five(g);
}

fn main() {
    shadow();
}
