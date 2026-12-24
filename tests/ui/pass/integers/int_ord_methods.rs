//@check-pass
//@compile-flags: -C debug-assertions=off

use std::cmp::Ordering;
use thrust_macros::{ensures, requires};
#[requires(true)]
#[ensures(result >= a && result >= b && (result == a || result == b))]
fn max(a: i32, b: i32) -> i32 {
    a.max(b)
}

#[requires(true)]
#[ensures(result <= a && result <= b && (result == a || result == b))]
fn min(a: i32, b: i32) -> i32 {
    a.min(b)
}

#[requires(true)]
#[ensures(
    (a < b ==> result == Some(Ordering::Less))
    && (a == b ==> result == Some(Ordering::Equal))
    && (a > b ==> result == Some(Ordering::Greater))
)]
fn partial_cmp(a: i32, b: i32) -> Option<Ordering> {
    a.partial_cmp(&b)
}

#[requires(true)]
#[ensures((result ==> a < b) && (a < b ==> result))]
fn lt(a: i32, b: i32) -> bool {
    a.lt(&b)
}

fn main() {
    let _ = (max(1, 2), min(1, 2), partial_cmp(1, 2), lt(1, 2));
}
