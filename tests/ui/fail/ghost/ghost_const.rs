//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ghost, requires};
use thrust_models::model::{Seq, UInt};
use thrust_models::Ghost;

#[requires(s.len() == 0)]
fn expect_empty(s: Ghost<Seq<UInt>>) {
    let _ = s;
}

fn main() {
    let s = ghost!(|| -> Seq<UInt> { Seq::singleton(Seq::<UInt>::empty().len()) });
    expect_empty(s);
}
