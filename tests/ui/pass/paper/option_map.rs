//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables -A unused_parens -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// Figure fig:option-map (Section 4.1, the generic `all`), as printed: the loop has no invariant.
// Changes: the attributes, `pre!`, `post!` and `forall` are imported by `use`; a `main`.
use thrust_macros::{ensures, post, pre, requires};
use thrust_models::forall;

#[requires(forall(|j: i64| 0 <= j && j < n ==> pre!(p(j))))]
#[ensures(result ==> forall(|j: i64| 0 <= j && j < n ==> post!(p(j), true)))]
fn all<P: Fn(i64) -> bool>(p: P, n: i64) -> bool {
    let mut i = 0;
    while i < n { if !p(i) { return false; } i += 1; }
    true
}

fn main() {}
