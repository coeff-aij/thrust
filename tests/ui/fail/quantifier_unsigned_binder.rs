//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/quantifier_unsigned_binder.rs`: the assumed `forall`s hold of every value of
// `u64` and `Option<u64>`, so they assume nothing false, and `result` is `0`, not `1`.
use thrust_models::forall;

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
    assert!(z == 1);
}
