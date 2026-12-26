//@error-in-other-file: Unsat
//@compile-flags: -Aunused -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@rustc-env: THRUST_OPTIMIZED_MIR=1

// At the check of `b[i]`, `j` may be no index of `s`.

#[thrust_macros::requires(i <= 2 && 0 < (*s).len())]
#[thrust_macros::ensures(result == (*s)[0][i])]
fn f(b: &[i64; 2], s: &[[i64; 2]], i: usize, n: usize) -> i64 {
    let mut j = n;
    let _ = b[i];
    j = 0;
    s[j][i]
}

fn main() {}
