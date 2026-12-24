//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A binder in the variant that has a parameter's name is the binder: the variant is `m`, which
// decreases at `f(n, m - 1)`.
use thrust_macros::{ensures, lemma, requires};
#[lemma]
#[thrust_macros::variant(match m { n => n })]
#[requires(n >= 0 && m >= 0)]
#[ensures(n >= 0)]
fn f(n: i64, m: i64) {
    if m > 0 {
        f(n, m - 1);
    }
}

fn main() {}
