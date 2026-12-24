//@check-pass
//@compile-flags: -Adead_code -Aunused
// `thrust::negated_implication` leaves implications written with `==>` or `implies`, a
// disjunction whose first disjunct is not negated, and code under `#[allow]`.
#![deny(thrust::negated_implication)]

#[thrust_macros::predicate]
fn positive_then(x: i64, y: i64) -> bool {
    thrust_models::implies(x > 0, y > 0)
}

#[thrust_macros::requires(x > 0 && y > 0 ==> x + y > 0)]
#[thrust_macros::requires(x > 4 || !(y > 4))]
#[thrust_macros::ensures(result == 0)]
fn contract(x: i64, y: i64) -> i64 {
    0
}

#[allow(thrust::negated_implication)]
fn allowed(x: i64) {
    thrust_macros::proof_assert!(|x: i64| !(x > 0) || x >= 0);
}

fn main() {}
