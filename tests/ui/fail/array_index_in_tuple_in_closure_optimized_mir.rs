//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@rustc-env: THRUST_OPTIMIZED_MIR=1

// Optimized MIR copies the reference to the tuple out of the closure after the check.

#[thrust_macros::requires(i <= (*t).0.len())]
#[thrust_macros::ensures(true)]
fn f(t: &([i64; 2], i64), i: usize) -> i64 {
    let get = |k: usize| t.0[k];
    get(i)
}

fn main() {}
