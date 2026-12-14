//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};
use std::ops::Deref;
use thrust_models::forall;

#[requires(forall(|f: F, r: &u64| thrust_macros::post!(<F as Deref>::deref(&f), r) ==> *r >= 0))]
#[ensures(result > 0)]
fn read<F: Deref<Target = u64> + Copy>(x: F) -> u64 {
    *x
}

fn main() {}
