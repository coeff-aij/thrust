//@check-pass
//@compile-flags: -C debug-assertions=off
// The twin of `fail/trust/uncontracted_under_trusted.rs`: a written contract is the trusted
// caller's to meet.

use thrust_macros::{ensures, requires};
#[requires(x > 0)]
#[ensures(true)]
fn g(x: i32) {
    assert!(x > 0);
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn t() {
    g(1)
}

fn main() {
    t()
}
