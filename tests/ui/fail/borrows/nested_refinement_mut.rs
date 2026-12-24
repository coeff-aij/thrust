//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

use thrust_macros::{param, ret};
#[param(x: &mut { v: i32 | v >= 0 })]
#[ret(&mut { v: i32 | v >= 0 })]
fn identity(x: &mut i32) -> &mut i32 {
    x
}

#[param(x: &mut { v: i32 | v >= 0 })]
#[ret(&mut { v: i32 | v >= 0 })]
fn reborrow(x: &mut i32) -> &mut i32 {
    *x = 1;
    identity(x)
}

#[param(x: &mut { v: i32 | v >= 0 })]
fn update(x: &mut i32) {
    *reborrow(x) = -1;
    assert!(*x >= 0);
}

fn main() {}
