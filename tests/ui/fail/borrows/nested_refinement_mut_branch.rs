//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

use thrust_macros::{param, ret};
#[param(x: &mut { v: i32 | v >= 0 })]
#[ret(&mut { v: i32 | v >= 0 })]
fn identity(x: &mut i32) -> &mut i32 {
    x
}

#[param(x: &mut { v: i32 | v >= 0 })]
#[param(choose_first: { b: bool | true })]
fn update(x: &mut i32, choose_first: bool) {
    let y = identity(x);
    if choose_first {
        *y = 1;
    } else {
        *y = 2;
    }
    *y = -1;
}

fn main() {}
