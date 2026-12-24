//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

use thrust_macros::param;
#[param(x: &mut { v: i32 | v >= 0 })]
fn overwrite(x: &mut i32) {
    *x = -1;
}

fn main() {}
