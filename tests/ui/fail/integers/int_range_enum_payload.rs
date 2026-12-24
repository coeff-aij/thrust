//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/integers/int_range_enum_payload.rs`: `pick` may return `Some(9)`.
use thrust_macros::{ensures, requires};
use thrust_models::forall;
use thrust_models::model::UIntN;

#[thrust::trusted]
#[requires(true)]
#[ensures(forall(|i: UIntN<64>| result == Some(i) ==> i < 10))]
fn pick() -> Option<usize> {
    unimplemented!()
}

fn main() {
    match pick() {
        Some(e) => assert!(e < 9),
        None => {}
    }
}
