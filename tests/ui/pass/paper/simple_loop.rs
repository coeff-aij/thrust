//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables -A unused_parens -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// Figure fig:simple-loop (Section 3.1), as printed. Changes: the attributes are imported by `use`;
// `#[context]` on the trait, which the paper elides; a `main`.
use thrust_macros::{context, ensures, predicate, requires};

#[context]
trait A {
    #[requires(Self::p(x))]
    #[ensures(Self::p(result))]
    fn f(&self, x: i64) -> i64;
    #[predicate] fn p(x: i64) -> bool;
}
#[requires(T::p(x))] #[ensures(T::p(result))]
fn target<T: A>(a: &T, x: i64) -> i64 {
    let mut v = x; let mut i = 0;
    while i < 3 { v = a.f(v); i += 1; }
    v
}

fn main() {}
