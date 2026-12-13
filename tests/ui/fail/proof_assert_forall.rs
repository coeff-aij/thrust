//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
use thrust_macros::proof_assert;
use thrust_models::forall;
// A quantified formula.
fn main() {
    let x = 1_i64;
    proof_assert!(|x: i64| forall(|k: i64| k == x));
}
