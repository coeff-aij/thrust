//@compile-flags: -Adead_code -C debug-assertions=off

// A predicate that calls itself at an associated type of its own type argument. The recursion
// ends in Rust (`<Vec<X> as F>::Out` is `X`), but Thrust does not normalize the call's type
// argument, which then contains the earlier one, so it is refused like growing recursion.
use thrust_macros::{ensures, predicate};
use thrust_models::Model;

trait F: Model {
    type Out: F;
}

impl F for i64 {
    type Out = i64;
}

impl<X: F> F for Vec<X> {
    type Out = X;
}

#[predicate] //~ ERROR: a predicate or logic function calls itself at an associated type of its own type arguments
fn p<T: F>(x: i64) -> bool {
    x == 0 || p::<T::Out>(x - 1)
}

#[ensures(p::<Vec<Vec<i64>>>(x))]
fn f(x: i64) {}

fn main() {}
