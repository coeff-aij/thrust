//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Each array is as long as its own const parameter.

#[thrust_macros::requires(i < N)]
#[thrust_macros::ensures(result == (*a)[i])]
fn f<const M: usize, const N: usize>(a: &[i64; M], b: &[i64; N], i: usize) -> i64 {
    a[i]
}

fn main() {}
