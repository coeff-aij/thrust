//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `g2`'s definition is made total (its result's `u64` has a fact), and its value's elements are
// checked to have their facts where its arguments are in its domain: `s.push(x - 1)` is `-1` at
// `x == 0`.
use thrust_macros::{ensures, logic};
use thrust_models::model::{Seq, UInt};

#[logic]
fn g2(s: Seq<UInt>, x: u64) -> (u64, Seq<UInt>) {
    (x, s.push(x - 1))
}

#[ensures(g2(Seq::empty(), x).0 == x)]
fn use_g2(x: u64) {}

fn main() {}
