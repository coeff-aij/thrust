//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The contract bounds `i` by the length of the array, not by the length its type gives.

#[thrust_macros::requires(j < (*a).len() && i <= (*a)[j].len())]
#[thrust_macros::ensures(result == (*a)[j][i])]
fn f(a: &[[i64; 2]], j: usize, i: usize) -> i64 {
    a[j][i]
}

fn main() {}
