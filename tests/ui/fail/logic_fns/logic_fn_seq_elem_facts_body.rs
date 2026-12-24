//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The twin of `append` in `pass/logic_fns/logic_fn_seq_elem_facts_from_args.rs`: the elements of
// `dec`'s value are checked to have the facts of `UInt` where those of its arguments do, and at `x
// == 0` its last element is `-1`, as the body's arithmetic is unbounded.
use thrust_macros::{ensures, logic};
use thrust_models::forall;
use thrust_models::model::{Seq, UInt};

#[logic]
fn dec(s: Seq<UInt>, x: u64) -> Seq<UInt> {
    s.push(x - 1)
}

#[ensures(forall(|s: Seq<UInt>| dec(s, x).len() == s.len() + 1))]
fn grow(x: u64) {}

fn main() {}
