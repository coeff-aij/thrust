//@check-pass
//@compile-flags: -C debug-assertions=off

// Integer bitwise and shift operators in bodies, computed on bit-vectors of the operand width.

use thrust_macros::{ensures, requires};
#[requires(i < 64)]
#[ensures(result >= 1)]
fn mask(i: usize) -> u64 {
    1 << i
}

fn main() {
    assert!(mask(63) >= 1);
}
