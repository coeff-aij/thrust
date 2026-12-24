//@error-in-other-file: its extern spec covers only the instances its tail call names
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// As `extern_spec_repeated_param_other_instance`, with a late-bound lifetime that shifts the
// indices of the target's parameters: the call at `i32` and `u64` is refused without a panic:
// it has no specification.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

trait K: Model {
    fn k(&self) -> i32;
}

impl K for i32 {
    fn k(&self) -> i32 {
        1
    }
}

impl K for u64 {
    fn k(&self) -> i32 {
        2
    }
}

fn f<'a, A: K, B: K>(_a: &'a A, b: B) -> i32 {
    b.k()
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == 1)]
fn _extern_spec_f<'a, T: K>(a: &'a T, b: T) -> i32 {
    f::<T, T>(a, b)
}

fn main() {
    let r = f(&1i32, 2u64);
    assert!(r == 1);
}
