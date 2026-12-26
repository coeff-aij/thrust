//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The trait's contract applies to the blanket impl where `T: Good` holds: its `m`, without a contract of its own,
// is checked against it there.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

trait Good {}

impl Good for i64 {}

trait Tr {
    fn m(&self) -> i64;
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == 1)]
fn _extern_spec_m<T: Tr + Good + Model>(t: &T) -> i64 {
    <T as Tr>::m(t)
}

impl<T: Model> Tr for T {
    fn m(&self) -> i64 {
        1
    }
}

#[requires(true)]
#[ensures(result == 1)]
fn one<T: Tr + Good + Model>(t: &T) -> i64 {
    t.m()
}

fn main() {
    assert!(one(&3_i64) == 1);
}
