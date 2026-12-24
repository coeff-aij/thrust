//@check-pass
//@compile-flags: -Adead_code -Aunused
// `thrust::noncanonical_bounds` leaves bounds written `lo <= x && x < hi`, bounds in separate
// contract attributes, a chain of comparisons, and two variable bounds in either order.
#![deny(thrust::noncanonical_bounds)]

#[thrust_macros::requires(0 <= i && i < n && n <= 100)]
#[thrust_macros::requires(j >= 1)]
#[thrust_macros::requires(j <= n)]
#[thrust_macros::requires(0 < j && j <= n)]
#[thrust_macros::requires(n >= j && i < j)]
#[thrust_macros::ensures(result == i)]
fn bounded(i: i64, j: i64, n: i64) -> i64 {
    i
}

fn main() {}
