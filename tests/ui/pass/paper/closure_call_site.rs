//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables -A unused_parens -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60 THRUST_SPLIT=3

// Figure fig:closure-call-site (Section 4.1, `client`), with `all` of fig:option-map, as printed:
// neither the loop of `all` nor the closure has a written specification. Changes: the attributes,
// `pre!`, `post!` and `forall` are imported by `use`; a `main`. Solved in parts (THRUST_SPLIT):
// each of the three answers `sat` in seconds, while PCSat gives no answer on the whole query in 300
// s.
use thrust_macros::{ensures, post, pre, requires};
use thrust_models::forall;

#[requires(forall(|j: i64| 0 <= j && j < n ==> pre!(p(j))))]
#[ensures(result ==> forall(|j: i64| 0 <= j && j < n ==> post!(p(j), true)))]
fn all<P: Fn(i64) -> bool>(p: P, n: i64) -> bool {
    let mut i = 0;
    while i < n { if !p(i) { return false; } i += 1; }
    true
}

#[requires(n > 0)] #[ensures(!result)]
fn client(n: i64) -> bool {
    let p = |x: i64| x != 0;
    all(p, n)
}

fn main() {}
