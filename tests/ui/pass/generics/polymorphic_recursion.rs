//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `fail/generics/polymorphic_recursion.rs`: `f` calls itself at its own type parameter.
use thrust_macros::{ensures, requires};
use thrust_models::Model;
#[derive(Clone)]
struct W<T>(T);

impl<T: Model> Model for W<T> {
    type Ty = W<T::Ty>;
}

#[requires(true)]
#[ensures(true)]
fn f<T: Clone + Model>(x: T, n: u32) {
    let _y = x.clone();
    if n > 0 {
        f(x, n - 1);
    }
}

fn main() {
    f(1i64, 3);
}
