//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The body knows that the array is as long as the const parameter, as its type says.

#[thrust_macros::requires(i <= N)]
#[thrust_macros::ensures(result == (*a)[i])]
fn f<const N: usize>(a: &[i64; N], i: usize) -> i64 {
    a[i]
}

fn main() {}
