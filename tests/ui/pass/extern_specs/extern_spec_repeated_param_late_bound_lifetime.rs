//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// As `extern_spec_repeated_param`, with a late-bound lifetime that shifts the indices of the
// target's parameters.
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
    let r = f(&1i32, 2i32);
    assert!(r == 1);
}
