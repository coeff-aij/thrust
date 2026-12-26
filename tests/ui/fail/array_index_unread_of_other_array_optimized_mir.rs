//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@rustc-env: THRUST_OPTIMIZED_MIR=1

// Each check asks for the array that it is of, though the lengths are equal.

#[thrust_macros::requires(i <= (*b).len() && i <= (*t).0.len())]
#[thrust_macros::ensures(result == (*t).0[i])]
fn f<const N: usize>(t: &([i64; N], i64), b: &[i64; N], i: usize) -> i64 {
    let _ = b[i];
    t.0[i]
}

fn main() {}
