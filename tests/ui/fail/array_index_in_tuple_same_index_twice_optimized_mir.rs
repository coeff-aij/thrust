//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@rustc-env: THRUST_OPTIMIZED_MIR=1

// Both checks are of the same index and against the same length; each asks for its own array.

#[thrust_macros::requires(i <= (*t).0.len() && i < (*t).0[i].len())]
#[thrust_macros::ensures(result == (*t).0[i][i])]
fn f(t: &([[i64; 2]; 2], i64), i: usize) -> i64 {
    t.0[i][i]
}

fn main() {}
