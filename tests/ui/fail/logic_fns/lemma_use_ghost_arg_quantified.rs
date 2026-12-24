//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// Twin of `quantified` in `pass/logic_fns/lemma_use_ghost_arg.rs`: the quantified use assumes the
// lemma's contract only where its precondition holds (`m > 0`), so `k >= 1` for every `k` is not
// given.

use thrust_macros::{ensures, lemma, requires};
use thrust_models::forall;
use thrust_models::model::UInt;
use thrust_models::Ghost;
use thrust_models::Model;

#[lemma]
#[requires(m > 0)]
#[ensures(g == g && m >= 1)]
fn positive<T: Copy + Model>(g: Ghost<T>, m: usize) {}

fn quantified<T: Copy + Model>(a: T) {
    thrust_macros::use_lemma!(forall(|m: usize| positive::<T>(thrust_macros::ghost!(|a: T| a), m)));
    thrust_macros::proof_assert!(|a: T| forall(|k: UInt| 1 <= k));
}

fn main() {
    quantified(3_i64);
}
