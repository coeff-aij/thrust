//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables -A unused_parens -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The pass test of the same name with `target`'s precondition dropped: the first call of `f` needs
// `T::p(x)`.
use thrust_macros::{context, ensures, predicate, requires};

#[context]
trait A {
    #[requires(Self::p(x))]
    #[ensures(Self::p(result))]
    fn f(&self, x: i64) -> i64;
    #[predicate] fn p(x: i64) -> bool;
}
#[ensures(T::p(result))]
fn target<T: A>(a: &T, x: i64) -> i64 {
    let mut v = x; let mut i = 0;
    while i < 3 { v = a.f(v); i += 1; }
    v
}

fn main() {}
