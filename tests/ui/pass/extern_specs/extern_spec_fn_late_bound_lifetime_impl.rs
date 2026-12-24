//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An extern spec of a trait method of `impl Tr for &T`, written as a free function: the impl's
// elided lifetime is a generic of the impl method, while the free function's lifetimes are
// late-bound.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

trait Tr {
    fn m(&self, x: i32) -> i32;
}

impl<T: Model> Tr for &T {
    fn m(&self, x: i32) -> i32 {
        x
    }
}

#[thrust::extern_spec_fn]
#[requires(x > 0)]
#[ensures(result == x)]
fn _extern_spec_m<'a, 'b, T: Model>(self_: &'a &'b T, x: i32) -> i32 {
    <&'b T as Tr>::m(self_, x)
}

struct S;
impl Model for S {
    type Ty = ();
}

fn main() {
    let r = (&S).m(5);
    assert!(r == 5);
}
