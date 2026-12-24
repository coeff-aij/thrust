//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// Dividing by a divisor that may be zero is an error: rustc emits the division-by-zero panic
// check even without debug assertions, and it is a goal.
#[thrust::callable]
fn quotient(x: u32, y: u32) -> u32 {
    x / y
}

fn main() {}
