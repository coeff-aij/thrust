//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};
use thrust_models::exists;

#[thrust::trusted]
#[thrust::callable]
fn rand() -> i32 { unimplemented!() }

#[requires(true)]
#[ensures(exists(|x: i32| result == 2 * x))]
fn f() -> i32 {
    let x = rand();
    x + x + x
}

fn main() {}
