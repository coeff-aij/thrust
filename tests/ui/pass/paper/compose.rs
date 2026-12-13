//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables -A unused_parens -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// Figure fig:compose (generics-full.tex), as printed: the closures passed by `client` have no
// written contract. Changes: the attributes, `pre!`, `post!`, `forall` and `exists` are imported by
// `use`; a `main`. Not valid as printed: rustc cannot infer the type of the binder `y` of `forall`
// and `exists` (E0282), so both are written `|y: i64|`.
use thrust_macros::{ensures, post, pre, requires};
use thrust_models::{exists, forall};

#[requires(pre!(f(x)) && forall(|y: i64| !post!(f(x), y) || pre!(g(y))))]
#[ensures( exists(|y: i64| post!(f(x), y) && post!(g(y), result)))]
fn compose<F: Fn(i64) -> i64, G: Fn(i64) -> i64>(x: i64, f: F, g: G) -> i64 {
    g(f(x))
}
#[requires(0 <= x && x < 1000)]
#[ensures(result > 0)]
fn client(x: i64) -> i64 {
    compose(x, |a: i64| a + 1, |b: i64| b * 2)
}

fn main() {}
