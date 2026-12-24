//@error-in-other-file: Unsat

use thrust_macros::{ensures, requires};
#[requires(true)]
#[ensures(result != x)]
fn rand_except(x: i64) -> i64 {
    if x == 0 {
        1
    } else {
        0
    }
}

#[requires(true)]
#[ensures((result == 1) || (result == -1) && result == 0)]
fn f(x: i64) -> i64 {
    let y = rand_except(x);
    if y > x {
        1
    } else if y < x {
        -1
    } else {
        0
    }
}

fn main() {
    assert!(rand_except(1) == 0);
}
