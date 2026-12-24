//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The twin of `pass/ghost/ghost_value_type_inferred.rs`: the ghost values are of the wrong value,
// so the preconditions fail, which they could not if the inferred value sort differed from the
// written one.

use thrust_macros::{ghost, requires};
use thrust_models::model::{Int, Seq};
use thrust_models::Ghost;

#[requires(g.len() == n)]
fn expect_len(g: Ghost<Seq<Int>>, n: usize) {
    let _ = g;
}

fn concrete(v: &Vec<i64>) {
    expect_len(ghost!(|v: &Vec<i64>| *v), v.len() + 1);
}

fn main() {
    concrete(&Vec::new());
}
