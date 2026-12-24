//@compile-flags: -C debug-assertions=off
// `hist_inv!` relates the states of a closure; a function item has none, and is rejected.

use thrust_macros::ensures;
#[thrust::trusted]
#[ensures(thrust_macros::hist_inv!(g, result))] //~ ERROR: `hist_inv!` is not supported
fn keep<G: Fn(i32) -> i32>(g: G) -> G {
    g
}

fn inc(x: i32) -> i32 {
    x + 1
}

fn main() {
    keep(inc);
}
