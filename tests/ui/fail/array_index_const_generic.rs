//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The length of the array is a const parameter, which the bounds check compares the index with.

#[thrust_macros::requires(i <= (*a).len())]
#[thrust_macros::ensures(result == (*a)[i])]
fn f<const N: usize>(a: &[i64; N], i: usize) -> i64 {
    a[i]
}

fn main() {}
