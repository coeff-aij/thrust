//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `make` takes `Default::default` to accept any arguments, as std.rs's spec says, so an extern spec at
// the type it is used at must accept them too.

use thrust_macros::{ensures, post, requires};
use thrust_models::Model;

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == false)]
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
    assert!(!flag);
}
