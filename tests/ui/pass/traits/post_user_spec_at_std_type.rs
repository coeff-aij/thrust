//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `post!` of a trait's method is the contract the trait writes, here std.rs's `Clone::clone`, at a
// type parameter and at the types it is instantiated with, also where a type has a spec of its own.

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
    let b = 1_i64;
    same(&a, &b);
    assert!(b == 1);
}
