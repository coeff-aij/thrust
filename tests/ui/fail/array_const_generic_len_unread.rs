//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The bounds check of an element that is never read compares with the const parameter.

#[thrust_macros::requires(i <= (*a).len())]
#[thrust_macros::ensures(true)]
fn f<const N: usize>(a: &[i64; N], i: usize) {
    let _ = a[i];
}

fn main() {}
