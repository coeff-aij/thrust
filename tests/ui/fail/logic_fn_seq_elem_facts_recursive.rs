//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The induction hypothesis at `bad`'s recursive call states the facts of the elements of its
// value under the premise, and does not hide the wrong base case `s.push(x - 1)`.
use thrust_models::forall;
use thrust_models::model::{Seq, UInt};

#[thrust_macros::variant(n)]
#[thrust_macros::logic]
fn bad(s: Seq<UInt>, n: i64, x: u64) -> Seq<UInt> {
    if n <= 0 {
        s.push(x - 1)
    } else {
        bad(s, n - 1, x)
    }
}

#[thrust_macros::ensures(forall(|s: Seq<UInt>| bad(s, n, x).len() >= 0))]
fn use_bad(n: i64, x: u64) {}

fn main() {}
