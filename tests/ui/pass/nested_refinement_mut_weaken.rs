//@check-pass
//@compile-flags: -C debug-assertions=off

use thrust_macros::{param, ret};
#[param(x: &mut { v: i32 | v >= 0 })]
#[ret(&mut { v: i32 | v >= 0 })]
fn weaken(x: &mut i32) -> &mut i32 {
    x
}

fn main() {}
