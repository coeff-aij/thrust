//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables

// A cast to `char` in a lemma does not give that its operand is a scalar value: without
// `THRUST_CHECK_OVERFLOW` a `u8` is any integer that is not negative.
#[thrust_macros::lemma]
#[thrust_macros::requires(true)]
#[thrust_macros::ensures(x < 1114112)]
fn is_scalar(x: u8) {
    let _c = x as char;
}

fn main() {}
