//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/traits/post_user_spec_at_std_type.rs`: `i64`'s own spec holds of any result, so
// if the call's `requires` read it, 2 would pass as a clone of 1.

use thrust_macros::{ensures, post, requires};
use thrust_models::Model;

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(true)]
fn _extern_spec_i64_clone(x: &i64) -> i64 {
    <i64 as Clone>::clone(x)
}

#[requires(post!(<T as Clone>::clone(x), *y))]
#[ensures(*y == *x)]
fn same<T: Clone + Model>(x: &T, y: &T) {}

fn main() {
    let a = 1_i64;
    let b = 2_i64;
    same(&a, &b);
    assert!(b == 1);
}
