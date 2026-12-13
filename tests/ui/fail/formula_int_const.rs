//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

use thrust_macros::{ensures, requires};
const WORD_BITS: u64 = 64;

#[requires(x <= u64::MAX / WORD_BITS)]
#[ensures(result <= u64::MAX - WORD_BITS && result % WORD_BITS == 0)]
fn words_to_bits(x: u64) -> u64 {
    x * WORD_BITS
}

#[requires(x == i64::MIN)]
#[ensures(result == i64::MAX)]
fn flip(x: i64) -> i64 {
    -(x + 1)
}

#[ensures(result == u128::MAX)]
fn top() -> u128 {
    u128::MAX
}

#[ensures(result == i128::MIN)]
fn bottom() -> i128 {
    i128::MIN
}

fn main() {}
