//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The spec here accepts no call of `bool`'s `default`, so its postcondition says nothing of the one
// that `make`, which takes std.rs's precondition `true`, makes.

use thrust_macros::{ensures, post, requires};
use thrust_models::Model;

#[thrust::extern_spec_fn]
#[requires(false)]
#[ensures(result == true)]
fn _extern_spec_bool_default() -> bool {
    <bool as Default>::default()
}

#[requires(true)]
#[ensures(post!(<T as Default>::default(), result))]
fn make<T: Default + Model>() -> T {
    T::default()
}

fn main() {
    let flag: bool = make();
    assert!(flag);
}
