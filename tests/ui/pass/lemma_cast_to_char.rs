//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables

// The operand of a cast to `char` is a scalar value, which a lemma has to be given: without
// `THRUST_CHECK_OVERFLOW` a `u8` is any integer that is not negative.
#[thrust_macros::lemma]
#[thrust_macros::requires(x < 256)]
#[thrust_macros::ensures(x < 1114112)]
fn is_scalar(x: u8) {
    let _c = x as char;
}

fn main() {}
