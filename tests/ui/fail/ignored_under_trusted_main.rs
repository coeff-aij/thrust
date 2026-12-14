//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A trusted `main` is a root of the ignored check: it runs the verified `g` at `S`, which runs
// `S`'s ignored `m`.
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
    #[thrust::ignored]
    fn m(&self) -> bool { //~ ERROR: a verified function can run it
        false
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
