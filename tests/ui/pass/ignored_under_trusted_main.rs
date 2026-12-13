//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `fail/ignored_under_trusted_main.rs`: `S`'s `m` is analyzed.
use thrust_macros::{ensures, requires};
use thrust_models::Model;
struct S(i32);

impl Model for S {
    type Ty = Self;
}

trait Tr {
    #[requires(true)]
    #[ensures(result == true)]
    fn m(&self) -> bool;
}

impl Tr for S {
    fn m(&self) -> bool {
        true
    }
}

#[requires(true)]
#[ensures(true)]
fn g<T: Tr>(x: &T) {
    assert!(x.m());
}

#[thrust::trusted]
#[thrust::callable]
fn main() {
    g(&S(1));
}
