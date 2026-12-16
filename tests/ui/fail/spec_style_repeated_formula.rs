//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused
// `thrust::repeated_formula` reports a long formula written three times, once, at the longest
// repeated formula. The assertion in `three` is broken.
#![warn(thrust::repeated_formula)]

#[thrust_macros::requires(
    x > 0 && (0 <= first && first < length && first + 1 <= length && length < 1000) //~ WARN: is written 3 times
)]
fn one(x: i64, first: i64, length: i64) {}

#[thrust_macros::requires(
    x > 1 && (0 <= first && first < length && first + 1 <= length && length < 1000)
)]
fn two(x: i64, first: i64, length: i64) {}

#[thrust_macros::requires(0 <= first && first < length && first + 1 <= length && length < 1000)]
fn three(first: i64, length: i64) {
    thrust_macros::proof_assert!(|first: i64| first > 0);
}

fn main() {}
