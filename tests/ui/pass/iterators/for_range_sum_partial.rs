//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `for_range_sum` with a `partial_invariant!`: the written part gives the sum over `produced`, and
// inference adds what the full form restates (the bounds of `iter_old`).

use core::ops::Range;
use thrust_macros::{ensures, requires};
use thrust_models::model::{Int, Seq};
use thrust_models::Ghost;

#[requires(n >= 0)]
#[ensures(2 * result == n * (n - 1))]
fn sum(n: i64) -> i64 {
    let mut s = 0;
    for i in 0..n {
        thrust_macros::partial_invariant!(|
            iter: Range<i64>,
            iter_old: Ghost<Range<i64>>,
            produced: Ghost<Seq<Int>>,
            s: i64
        |
            2 * s == produced.len() * (produced.len() - 1));
        s += i;
    }
    s
}

fn main() {
    assert!(sum(4) == 6);
}
