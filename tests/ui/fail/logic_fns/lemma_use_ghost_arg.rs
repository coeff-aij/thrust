//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// Twin of `pass/logic_fns/lemma_use_ghost_arg.rs`: the ghost argument is another value than the
// lemma's second argument, so the lemma's precondition fails at the use.

use thrust_macros::{ensures, lemma, requires};
use thrust_models::Ghost;
use thrust_models::Model;

#[lemma]
#[requires(g == v)]
#[ensures(g == v)]
fn same_value<T: Copy + Model>(g: Ghost<T>, v: T) {}

fn generic<T: Copy + Model>(a: T, b: T) {
    thrust_macros::use_lemma!(same_value(thrust_macros::ghost!(|b: T| b), a));
}

fn main() {
    generic(3_i64, 5_i64);
}
