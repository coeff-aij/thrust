//@compile-flags: -C debug-assertions=off -A unused-variables -A unused_parens -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_SPLIT=3

// needs solver: the parts of `client` hold, and only that of `all` is refuted.

// The pass test of the same name with `client` admitting `n == 0`, where `all` returns `true`.
// Solved in parts, the error is at `all`, analyzed again with `client` and its closure.
use thrust_macros::{ensures, post, pre, requires};
use thrust_models::forall;

#[requires(forall(|j: i64| 0 <= j && j < n ==> pre!(p(j))))]
#[ensures(result ==> forall(|j: i64| 0 <= j && j < n ==> post!(p(j), true)))]
fn all<P: Fn(i64) -> bool>(p: P, n: i64) -> bool {
    //~^ ERROR: Unsat
    let mut i = 0;
    while i < n { if !p(i) { return false; } i += 1; }
    true
}

#[requires(n >= 0)] #[ensures(!result)]
fn client(n: i64) -> bool {
    let p = |x: i64| x != 0;
    all(p, n)
}

fn main() {}
