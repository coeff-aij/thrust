//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The method of an impl with a lifetime does not keep the `ensures` of its free-function extern
// spec, whose own lifetimes are late-bound: its body is checked against the spec.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

trait Tr {
    fn m(&self, x: i32) -> i32;
}

impl<T: Model> Tr for &T {
    fn m(&self, x: i32) -> i32 {
        x + 1
    }
}

#[thrust::extern_spec_fn]
#[requires(x > 0)]
#[ensures(result == x)]
fn _extern_spec_m<'a, 'b, T: Model>(self_: &'a &'b T, x: i32) -> i32 {
    <&'b T as Tr>::m(self_, x)
}

fn main() {
    let v = 1u32;
    let r = &v;
    let y = r.m(3);
    assert!(y == 3);
}
