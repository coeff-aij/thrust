//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `fail/logic_fns/logic_fn_seq_elem_facts_guard.rs` through the `:law` of an opaque declaration: it
// states the facts of `g`'s value's elements under `x >= 0` too.
use m::g;
use thrust_macros::{ensures, logic};
use thrust_models::model::{Seq, UInt};

mod m {
    use thrust_macros::logic;
    use super::{Seq, UInt};
    #[logic]
    #[thrust::opaque]
    pub fn g(s: Seq<UInt>, x: u64) -> Seq<UInt> {
        s.push(x)
    }
}

#[logic]
fn h(x: u64) -> Seq<UInt> {
    g(Seq::empty(), x - 1)
}

#[ensures(h(x).len() >= 0)]
fn use_h(x: u64) {}

fn main() {}
