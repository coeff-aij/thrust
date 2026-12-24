//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

use thrust_macros::param;
#[param(x: Box<{ v: i32 | v >= 0 }>)]
fn overwrite(mut x: Box<i32>) {
    *x = -1;
}

fn main() {}
