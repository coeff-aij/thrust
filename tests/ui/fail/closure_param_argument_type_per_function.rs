//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `T::Y` is an abstract type in `apply` and `bool` in `apply_bool`: the contract of the impl's
// closure parameter is read under the `where` clauses of each function. `apply_bool`
// does not require the precondition of its call.
use thrust_macros::{context, ensures, requires};
use thrust_models::Model;

trait P: Model {
    type Y: Model;
}
struct C<T, F>(T, F);

#[context]
impl<T: P, F: Fn(T::Y) -> bool> C<T, F> {
    #[requires(thrust_macros::pre!(f(y)))]
    #[ensures(thrust_macros::post!(f(y), result))]
    fn apply(f: F, y: T::Y) -> bool {
        f(y)
    }

    #[ensures(thrust_macros::post!(f(y), result))]
    fn apply_bool(f: F, y: bool) -> bool
    where
        T: P<Y = bool>,
    {
        f(y)
    }
}

fn main() {}
