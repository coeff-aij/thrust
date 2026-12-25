//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A use of a lemma passes on the const parameter that only the type of its argument names, in a
// block that does not read the parameter otherwise.
use thrust_macros::{ensures, lemma, requires, use_lemma};

#[lemma]
#[requires(N > 0)]
#[ensures(N + N > N)]
fn doubled_is_greater<const N: usize>(xs: &[i64; N]) {}

#[requires(M > 0)]
#[ensures(true)]
fn f<const M: usize, const N: usize>(ys: &[i64; M], xs: &[i64; N]) {
    use_lemma!(doubled_is_greater(xs));
}

fn main() {}
