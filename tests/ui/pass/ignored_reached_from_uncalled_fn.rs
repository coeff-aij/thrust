//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `fail/ignored_reached_from_uncalled_fn.rs`: `S`'s `eq` is checked against the trait's
// spec, which `g` relies on through `<&S as PartialEq>::eq`.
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
fn g(a: &S) {
    assert!(a == a);
}

fn main() {}
