//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The pass twin adding one more than each item.
use core::ops::Range;
use thrust_macros::{ensures, requires};
use thrust_models::FnParam;
use thrust_models::model::{Int, Seq};
use thrust_models::Ghost;

#[requires(n >= 0)]
#[ensures(2 * result == n * (n - 1))]
fn sum(n: i64) -> i64 {
    let mut s = 0;
    for i in 0..n {
        thrust_macros::invariant!(|
            iter: Range<i64>,
            iter_old: Ghost<Range<i64>>,
            produced: Ghost<Seq<Int>>,
            s: i64,
            n: FnParam<i64>
        |
            0 <= n.at_entry()
            && iter_old.start == 0
            && iter_old.end == n.at_entry()
            && 2 * s == produced.len() * (produced.len() - 1));
        s += i + 1;
    }
    s
}

fn main() {
    assert!(sum(4) == 6);
}
