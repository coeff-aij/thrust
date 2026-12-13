//@error-in-other-file: is `#[thrust::ignored]`
//@compile-flags: -C debug-assertions=off

// A direct call of an ignored function, which has no type.

use thrust_macros::{ensures, requires};
#[thrust::ignored]
fn helper(x: i32) -> i32 {
    x
}

#[requires(true)]
#[ensures(true)]
fn g() {
    let _ = helper(1);
}

fn main() {}
