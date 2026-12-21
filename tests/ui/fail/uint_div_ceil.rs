//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::ensures;
const WORD_BITS: usize = 64;

#[ensures(result * WORD_BITS >= bits && result * WORD_BITS < bits + WORD_BITS - 1)]
fn num_words(bits: usize) -> usize {
    bits.div_ceil(WORD_BITS)
}

fn main() {
    assert!(7u64.div_ceil(8) == 1);
    assert!(16u8.div_ceil(8) == 2);
    assert!(17u32.div_ceil(8) == 3);
}
