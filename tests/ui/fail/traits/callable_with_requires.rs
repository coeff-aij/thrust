//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `#[thrust::callable]` states the precondition `true`, so a spec with it takes no `requires`,
// also where nothing uses the spec.

use std::ops::AddAssign;
use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[thrust::extern_spec_fn]
#[thrust::callable]
#[requires(x > 0)]
//~v ERROR: is a whole contract
#[ensures(true)]
fn _extern_spec_add_assign<T: AddAssign<i64> + Model>(t: &mut T, x: i64) {
    <T as AddAssign<i64>>::add_assign(t, x)
}

fn main() {
    let n = 1_i64;
}
