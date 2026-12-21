//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables -A unused_parens -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The pass test of the same name with the second closure returning `None` for `a <= 0`.
use thrust_macros::{ensures, post, pre, requires};

#[requires(pre!(f(x)) && pre!(g(x)))]
#[ensures((result != None && post!(f(x), result)) || post!(g(x), result))]
fn first_some<F: Fn(i64) -> Option<i64>, G: Fn(i64) -> Option<i64>>(x: i64, f: F, g: G)
    -> Option<i64>
{
    match f(x) { Some(y) => Some(y),
                 None => g(x), }
}
#[ensures(result != None)]
fn parse(x: i64) -> Option<i64> {
    first_some(x, |a: i64| if a > 10 { Some(a) } else { None }, |a: i64| if a > 0 { Some(a + 1) } else { None })
}

fn main() {}
