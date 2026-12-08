//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The twin of `fail/logic_fn_seq_elem_facts_guard.rs`: `h`'s call of `g` at `x`, where `x >= 0`,
// gives `h`'s value the facts of its elements.
use thrust_models::model::{Seq, UInt};

#[thrust_macros::logic]
fn g(s: Seq<UInt>, x: u64) -> Seq<UInt> {
    s.push(x)
}

#[thrust_macros::logic]
fn h(x: u64) -> Seq<UInt> {
    g(Seq::empty(), x)
}

#[thrust_macros::ensures(h(x).len() == 1)]
fn use_h(x: u64) {}

fn main() {}
