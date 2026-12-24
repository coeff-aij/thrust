//@check-pass
//@compile-flags: -C debug-assertions=off

// Dividing by a divisor that the precondition keeps non-zero is fine.
use thrust_macros::requires;

#[requires(y > 0)]
fn quotient(x: u32, y: u32) -> u32 {
    x / y
}

fn main() {}
