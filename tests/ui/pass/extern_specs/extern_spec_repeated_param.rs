//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An extern spec whose tail call passes one parameter twice (`f::<T, T>`) covers only the
// instances with `A = B`: the body of `f` is checked against the spec there, and a call at such
// an instance takes the contract.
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

fn f<A: K, B: K>(_a: A, b: B) -> i32 {
    b.k()
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == 1)]
fn _extern_spec_f<T: K>(a: T, b: T) -> i32 {
    f::<T, T>(a, b)
}

fn main() {
    let r = f(1i32, 2i32);
    assert!(r == 1);
}
