//@check-pass
//@compile-flags: -C debug-assertions=off

use thrust_macros::{ensures, requires};
#[requires(x >= y)]
#[ensures(result == x - y)]
fn diff(x: u32, y: u32) -> u32 {
    x - y
}

fn main() {}
