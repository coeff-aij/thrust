//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The operand of a cast to `char` is a scalar value, which a lemma has to be given: for an element
// of a slice, by a quantified premise.
use thrust_models::{forall, model::Int};

#[thrust_macros::lemma]
#[thrust_macros::requires(s.len() > 0)]
#[thrust_macros::requires(forall(|i: Int| (0 <= i && i < s.len()) ==> s[i] < 256))]
#[thrust_macros::ensures(s[0] < 1114112)]
fn first_is_scalar(s: &[u8]) {
    let _c = s[0] as char;
}

fn main() {}
