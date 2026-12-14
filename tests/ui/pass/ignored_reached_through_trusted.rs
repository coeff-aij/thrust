//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `fail/ignored_reached_through_trusted.rs`: `S`'s `eq` is checked against the trait's
// spec, which the verified `g` relies on at `S`.
use thrust_macros::{ensures, requires};
use thrust_models::Model;
struct S(i32);

impl Model for S {
    type Ty = Self;
}

impl PartialEq for S {
    fn eq(&self, o: &S) -> bool {
        self.0 == o.0
    }
}

#[requires(true)]
#[ensures(true)]
fn g<T: PartialEq + Model>(a: &T) {
    assert!(a == a);
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn t() {
    g(&S(1))
}

fn main() {
    t()
}
