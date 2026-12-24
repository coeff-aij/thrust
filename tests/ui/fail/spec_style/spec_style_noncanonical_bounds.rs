//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused
//@no-rustfix
// `thrust::noncanonical_bounds` asks for `lo <= x && x < hi` where two adjacent conjuncts bound
// one operand otherwise. The postcondition is broken.
#![warn(thrust::noncanonical_bounds)]

#[thrust_macros::requires(i >= 0 && i < n)] //~ WARN: bounds not written
//~^ HELP: write `0 <= i && i < n`
#[thrust_macros::requires(n > 0 && i < n && 0 <= i)] //~ WARN: bounds not written
//~^ HELP: write `0 <= i && i < n`
#[thrust_macros::ensures(result == i + 1)]
fn bounded(i: i64, n: i64) -> i64 {
    i
}

fn main() {}
