//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The trait's contract applies to the blanket impl where `T: Good` holds, so the impl cannot write one, and the
// error says where.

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

#[thrust_macros::context]
impl<T: Model> Tr for T {
    #[requires(true)]
    #[ensures(result == 1)]
    fn m(&self) -> i64 {
        //~^ ERROR: applies to it where `T: Good` holds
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
