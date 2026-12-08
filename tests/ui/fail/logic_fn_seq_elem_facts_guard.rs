//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `g`'s definition is not made total (`Seq<UInt>` states no fact outside its elements), so
// the facts of its value's elements hold only where `x >= 0` too: `h`'s call at `x - 1`, which is
// `-1` at `x == 0`, does not give `h`'s value those facts.
use thrust_models::model::{Seq, UInt};

#[thrust_macros::logic]
fn g(s: Seq<UInt>, x: u64) -> Seq<UInt> {
    s.push(x)
}

#[thrust_macros::logic]
fn h(x: u64) -> Seq<UInt> {
    g(Seq::empty(), x - 1)
}

#[thrust_macros::ensures(h(x).len() == 1)]
fn use_h(x: u64) {}

fn main() {}
