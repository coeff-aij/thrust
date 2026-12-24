//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A cast of an element to `char` in a lemma does not give that the element is a scalar value.
#[thrust_macros::lemma]
#[thrust_macros::requires(s.len() > 0)]
#[thrust_macros::ensures(s[0] < 1114112)]
fn first_is_scalar(s: &[u8]) {
    let _c = s[0] as char;
}

fn main() {}
