//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `fail/ignored_inherited_default.rs`: the default `d` that `S` inherits is analyzed.

use thrust_macros::{ensures, requires};
trait Tr {
    fn d(&self) -> i32 {
        0
    }
}

struct S;

impl Tr for S {}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn h<T: Tr>(x: &T) -> i32 {
    x.d()
}

fn main() {
    h(&S);
}
