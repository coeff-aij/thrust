//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// The function's precondition is required through the reference.

use thrust_macros::{ensures, requires};
#[thrust::trusted]
#[requires(thrust_macros::pre!(g(x)))]
#[ensures(thrust_macros::post!(g(x), result))]
fn apply<G: Fn(i32) -> i32>(g: G, x: i32) -> i32 {
    g(x)
}

#[requires(x < 100)]
#[ensures(result == x + 1)]
fn inc(x: i32) -> i32 {
    x + 1
}

fn main() {
    apply(&inc, 100);
}
