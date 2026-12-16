//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// Dividing by a divisor that may be zero is an error: the quotient of an unsigned division by
// zero would be no value of its type.
use thrust_macros::requires;

#[requires(x >= 0)]
fn quotient(x: u32, y: u32) -> u32 {
    x / y
}

fn main() {}
