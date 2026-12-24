//@check-pass
//@compile-flags: -C debug-assertions=off

// A trusted body is not analyzed, so its call of an unreachable function is its author's
// responsibility, as any call in a trusted body is (`fail/trust/unreachable_call.rs` is a verified
// one).

use thrust_macros::{ensures, requires};

#[thrust::unreachable]
fn helper(_x: i32) -> i32 {
    unimplemented!()
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn t(x: i32) -> i32 {
    helper(x)
}

fn main() {
    let _ = t(1);
}
