//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The drop of a lemma's parameter does not resolve it: the contract is assumed of every pair of a
// current and a final value, also of a borrow that is still written through.
use thrust_models::model::{Int, Mut};

#[thrust_macros::lemma]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(*x == !x)]
fn resolved(x: Mut<Int>) {}

fn main() {
    let mut n: i64 = 0;
    let p = &mut n;
    thrust_macros::use_lemma!(forall(|x: Mut<Int>| resolved(x)));
    *p = 5;
    assert!(n == 5);
}
