//@check-pass
//@compile-flags: -C debug-assertions=off

// A `char` literal in a specification is its code point and a byte literal its `u8` value.

use thrust_macros::{ensures, requires};
#[requires('a' <= c && c <= 'z')]
#[ensures(97 <= result && result <= 122)]
fn lower_code(c: char) -> u32 {
    c as u32
}

#[requires(b == b'0')]
#[ensures(result == 48)]
fn zero_byte(b: u8) -> u8 {
    b
}

fn main() {
    lower_code('q');
    zero_byte(b'0');
}
