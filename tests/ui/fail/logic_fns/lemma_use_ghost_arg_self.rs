//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// Twin of `Pair::check` in `pass/logic_fns/lemma_use_ghost_arg.rs`: the ghost argument names `Self`
// and is another value than the lemma's second argument, so the precondition fails at the use.

use thrust_macros::{ensures, lemma, requires};
use thrust_models::Ghost;
use thrust_models::Model;

#[lemma]
#[requires(g == v)]
#[ensures(g == v)]
fn same_value<T: Copy + Model>(g: Ghost<T>, v: T) {}

#[derive(Clone, Copy)]
struct Pair {
    a: i64,
    b: i64,
}

impl Model for Pair {
    type Ty = (thrust_models::model::Int, thrust_models::model::Int);
}

impl Pair {
    fn check(&self, other: Pair) {
        thrust_macros::use_lemma!(same_value(thrust_macros::ghost!(|self: &Self| *self), other));
    }
}

fn main() {
    Pair { a: 1, b: 2 }.check(Pair { a: 3, b: 4 });
}
