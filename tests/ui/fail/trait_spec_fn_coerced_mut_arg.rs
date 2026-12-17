//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `&s` of an `s: &mut [i64]`, coerced to `&[i64]` at a trait's logic function or predicate called
// at a type parameter, is the current value, of the same sort as `&*s`.
use thrust_macros::{ensures, requires};
trait Measure {
    #[thrust_macros::logic]
    fn head(s: &[i64]) -> i64;

    #[thrust_macros::predicate]
    fn good(s: &[i64]) -> bool;
}

#[requires(T::good(&*s))]
#[ensures(T::head(&s) == T::head(&*s) + 1 && T::good(&s))]
fn f<T: Measure>(s: &mut [i64]) {}

fn main() {}
