//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The contract bounds `i` by the length of the array, not by the length its type gives.

#[thrust_macros::requires(i <= (*t).0.len())]
#[thrust_macros::ensures(result == (*t).0[i])]
fn f(t: &([i64; 2], i64), i: usize) -> i64 {
    t.0[i]
}

fn main() {}
