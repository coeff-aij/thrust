//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
// A function without a contract that a trusted body calls is checked under `requires(true)`.

use thrust_macros::{ensures, requires};
fn g(x: i32) {
    assert!(x > 0);
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn t() {
    g(0)
}

fn main() {
    t()
}
