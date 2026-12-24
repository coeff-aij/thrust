//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

use thrust_macros::ensures;
#[ensures(result == x - y)]
fn diff(x: u32, y: u32) -> u32 {
    x - y
}

fn main() {}
