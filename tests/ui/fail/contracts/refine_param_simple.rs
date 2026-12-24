//@error-in-other-file: Unsat

use thrust_macros::{param, ret};
#[param(x: { v: i32 | v > 0 })]
#[ret({ r: i32 | r > x })]
fn f(x: i32) -> i32 {
    x
}

fn main() {}
