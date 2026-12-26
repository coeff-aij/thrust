//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@rustc-env: THRUST_OPTIMIZED_MIR=1

// The check of `b[i]` does not ask for the length of `a`, which is longer.

#[thrust_macros::requires(i < 2)]
#[thrust_macros::ensures(result == (*a)[i])]
fn f(a: &[i64; 2], b: &[i64; 1], i: usize) -> i64 {
    let _ = b[i];
    a[i]
}

fn main() {}
