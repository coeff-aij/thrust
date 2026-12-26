//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The payload is related to a parameter of the caller, as the refinement of `wrap` asks.

use thrust_macros::{context, ensures, requires, sig};
use thrust_models::Model;

enum Wrap<T> {
    Of(T),
}

impl<T: Model> Model for Wrap<T> {
    type Ty = Wrap<<T as Model>::Ty>;
}

#[sig(fn(_n: T, wrap: Wrap<{ v: T | v == _n }>) -> { r: T | r == _n })]
fn unwrap<T: Copy + Model>(_n: T, wrap: Wrap<T>) -> T {
    let Wrap::Of(v) = wrap;
    v
}

#[context]
#[requires(true)]
#[ensures(result == n)]
fn wrap_and_unwrap<T: Copy + Model>(n: T, m: T) -> T {
    unwrap(n, Wrap::Of(m))
}

fn main() {
    wrap_and_unwrap(1_i64, 2_i64);
}
