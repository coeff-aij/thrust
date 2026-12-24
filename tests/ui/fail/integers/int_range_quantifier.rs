//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/integers/int_range_quantifier.rs`: `255` is a `UIntN<8>`.
use thrust_macros::ensures;
use thrust_models::forall;
use thrust_models::model::UIntN;

#[ensures(forall(|i: UIntN<8>| i < 255))]
fn ranges() {}

fn main() {}
