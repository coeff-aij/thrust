//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The proof of `payload_nonneg` reads an unsigned payload, which is `>= 0`, so the quantified use says
// it of the values whose payload is, and not of `Some(-1)`, which would make it false.

use thrust_macros::{ensures, lemma, requires, use_lemma};

#[lemma]
#[requires(true)]
#[ensures(match x { Some(n) => n >= 0, None => true })]
fn payload_nonneg(x: Option<usize>) {
    match x {
        Some(n) => {
            let _read = n;
        }
        None => {}
    }
}

fn main() {
    use_lemma!(forall(|x: Option<usize>| payload_nonneg(x)));
    let zero = 0i64;
    assert!(zero == 1);
}
