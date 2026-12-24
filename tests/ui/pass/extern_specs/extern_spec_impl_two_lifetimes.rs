//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A free-function extern spec of a method of an impl with two lifetimes (`impl<'x, 'y, T> Tr for
// &'x &'y T`), all late-bound in the spec: `T` is the method's third generic and the spec's first.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

trait Tr {
    fn m(&self, x: i32) -> i32;
}

impl<'x, 'y, T: Model> Tr for &'x &'y T {
    fn m(&self, x: i32) -> i32 {
        x + 1
    }
}

#[thrust::extern_spec_fn]
#[requires(x > 0)]
#[ensures(result == x + 1)]
fn _extern_spec_m<'a, 'x, 'y, T: Model>(self_: &'a &'x &'y T, x: i32) -> i32 {
    <&'x &'y T as Tr>::m(self_, x)
}

fn main() {
    let v = 1u32;
    let r = &v;
    let rr = &r;
    let y = rr.m(3);
    assert!(y == 4);
}
