//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `fail/ignored_trait_impl_reused.rs`: an `eq` that is not ignored is checked against
// the trait's spec, which the reused contracts of `g` and `h` rely on at `S`.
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
fn g<T: PartialEq + Model>(a: &T) -> bool {
    *a == *a
}

#[requires(true)]
#[ensures(true)]
fn h<U: PartialEq + Model>(a: &U) -> bool {
    g(a)
}

fn main() {
    let _ = h(&S(1));
}
