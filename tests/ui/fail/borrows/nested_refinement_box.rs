//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

use thrust_macros::{param, ret};
#[param(n: { v: i32 | v >= 0 })]
#[ret(Box<{ v: i32 | v >= 0 }>)]
fn make(n: i32) -> Box<i32> {
    Box::new(-1)
}

#[param(x: Box<{ v: i32 | v >= 0 }>)]
#[ret(Box<{ v: i32 | v >= 0 }>)]
fn identity(mut x: Box<i32>) -> Box<i32> {
    *x = 1;
    x
}

fn main() {
    assert!(*identity(make(0)) >= 0);
}
