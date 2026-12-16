//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};
use thrust_models::exists;

/// The model of `usize`, which carries its width while `THRUST_CHECK_OVERFLOW` is set.
#[cfg(not(thrust_check_overflow))]
type USize = thrust_models::model::UInt;
#[cfg(thrust_check_overflow)]
type USize = thrust_models::model::UIntN<64>;


#[requires(exists(|k: USize| x == Some(k) && k < 5))]
#[ensures(true)]
fn test(x: Option<usize>) {
    let v = x.unwrap();
    assert!(v < 4);
}

fn main() {
    test(Some(4));
}
