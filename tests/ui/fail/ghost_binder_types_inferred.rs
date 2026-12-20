//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The twin of `pass/ghost_binder_types_inferred.rs`: the ghost term is of a different length than
// the precondition asks, so the precondition fails; the binder's type, taken from the variable by
// rustc, gives the term the model it has when the type is written.

use thrust_macros::{ghost, requires};
use thrust_models::model::{Int, Seq};
use thrust_models::Ghost;

#[requires(g.len() == n)]
fn expect_len(g: Ghost<Seq<Int>>, n: usize) {
    let _ = g;
}

fn wrong(v: &Vec<i64>) {
    expect_len(ghost!(|v| *v), v.len() + 1);
}

fn main() {
    wrong(&Vec::new());
}
