//@check-pass
//@compile-flags: -Adead_code -Aunused
// `thrust::repeated_formula` leaves a long formula written twice and a short one written three
// times.
#![deny(thrust::repeated_formula)]

#[thrust_macros::requires(0 <= second && second < length && second + 1 <= length && length < 1000)]
#[thrust_macros::requires(
    x > 2 && (0 <= second && second < length && second + 1 <= length && length < 1000)
)]
fn written_twice(x: i64, second: i64, length: i64) {}

#[thrust_macros::requires(0 <= x && x < 10)]
#[thrust_macros::ensures(0 <= x && x < 10)]
fn short(x: i64) {
    thrust_macros::proof_assert!(|x: i64| 0 <= x && x < 10);
}

fn main() {}
