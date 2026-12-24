//@check-pass
//@compile-flags: -Adead_code -Aunused
// An `#[allow]` on a module silences the spec-style lints for the formulas written in it,
// including `thrust::repeated_formula`, which is reported once for the whole crate.
#![deny(thrust::negated_implication, thrust::repeated_formula)]

#[allow(thrust::negated_implication, thrust::repeated_formula)]
mod quiet {
    #[thrust_macros::requires(!(x > 0) || x >= 1)]
    #[thrust_macros::requires(0 <= first && first < length && first + 1 <= length && length < 1000)]
    fn one(x: i64, first: i64, length: i64) {}

    #[thrust_macros::requires(0 <= first && first < length && first + 1 <= length && length < 1000)]
    fn two(first: i64, length: i64) {}

    #[thrust_macros::requires(0 <= first && first < length && first + 1 <= length && length < 1000)]
    fn three(first: i64, length: i64) {}
}

fn main() {}
