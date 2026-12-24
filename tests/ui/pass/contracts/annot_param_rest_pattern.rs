//@check-pass
//@compile-flags: -C debug-assertions=off

use thrust_macros::{ensures, requires};
#[requires(true)]
#[ensures(result == d)]
fn last((_a, .., _c, d): (i64, i64, i64, i64)) -> i64 {
    d
}

fn main() {
    last((1, 2, 3, 4));
}
