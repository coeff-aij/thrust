//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Without `THRUST_CHECK_OVERFLOW`, a variable a quantifier binds at an unsigned type, or at an enum
// with an unsigned payload, ranges over the values of its type: the integer and the payload are
// `>= 0`, so a checked `forall` may use it, and an assumed `forall` true of every value assumes
// nothing false.
use thrust_models::forall;

#[thrust_macros::ensures(forall(|n: u64| n + 1 > 0))]
#[thrust_macros::ensures(forall(|o: Option<u64>| match o {
    Some(n) => n + 1 > 0,
    None => true,
}))]
fn facts() {}

#[thrust::trusted]
#[thrust_macros::ensures(result == 0 && forall(|n: u64| n >= 0) && forall(|o: Option<u64>| match o {
    Some(n) => n >= 0,
    None => true,
}))]
fn zero() -> i64 {
    0
}

fn main() {
    let z = zero();
    assert!(z == 0);
}
