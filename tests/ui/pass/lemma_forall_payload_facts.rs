//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The proof of `payload_nonneg` reads an unsigned payload, which is `>= 0`, so the quantified use says
// it of the values whose payload is: `x`, once its payload is read.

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

#[ensures(match x { Some(n) => n >= 0, None => true })]
fn at_value(x: Option<usize>) {
    use_lemma!(forall(|y: Option<usize>| payload_nonneg(y)));
    match x {
        Some(n) => {
            let _read = n;
        }
        None => {}
    }
}

fn main() {
    at_value(Some(3));
}
