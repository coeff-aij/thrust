//@compile-flags: -C debug-assertions=off -C opt-level=3
//@rustc-env: THRUST_OPTIMIZED_MIR=1
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// At `-C opt-level=3` rustc would inline the verified `g` into the trusted `t`; Thrust reads MIR
// without inlining, so `g::<S>` stays verified code and its call of `S`'s ignored `m` stops.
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
#[inline(always)]
fn g<T: Tr>(x: &T) -> i32 {
    assert!(x.m());
    1
}

#[thrust::trusted]
#[thrust::callable]
fn t() -> i32 {
    g(&S(1))
}

fn main() {
    t();
}
