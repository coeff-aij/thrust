//@compile-flags: -C debug-assertions=off
// `pre!` of a function item takes as many arguments as the function.

use thrust_macros::{ensures, requires};
#[requires(x < 100)]
#[ensures(result == x + 1)]
fn inc(x: i32) -> i32 {
    x + 1
}

#[thrust::trusted]
#[requires(thrust_macros::pre!(g(x, x)))] //~ ERROR: `pre!` arity mismatch: the callee takes 1 argument(s), given 2
#[ensures(true)]
fn apply<G: Fn(i32) -> i32>(g: G, x: i32) -> i32 {
    g(x)
}

fn main() {
    apply(inc, 200);
}
