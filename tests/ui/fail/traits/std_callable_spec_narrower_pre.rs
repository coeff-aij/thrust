//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The spec here accepts no call of `i64`'s `default`, so its postcondition says nothing of the one
// that `make`, which takes std.rs's precondition `true`, makes.

use thrust_macros::{ensures, post, requires};
use thrust_models::Model;

#[thrust::extern_spec_fn]
#[requires(false)]
#[ensures(result == 1)]
fn _extern_spec_i64_default() -> i64 {
    <i64 as Default>::default()
}

#[requires(true)]
#[ensures(post!(<T as Default>::default(), result))]
fn make<T: Default + Model>() -> T {
    T::default()
}

fn main() {
    let int: i64 = make();
    assert!(int == 1);
}
