//@compile-flags: -C debug-assertions=off

// `#[thrust::unreachable]` is the whole contract, `requires(false)` with `ensures(true)`, and
// takes no `requires` of its own.

use thrust_macros::requires;

#[thrust::unreachable]
#[requires(true)]
fn f() {} //~ ERROR: it takes no `requires`, `ensures` or `#[thrust::callable]`

fn g(b: bool) {
    if b {
        f();
    }
}

fn main() {
    g(false);
}
