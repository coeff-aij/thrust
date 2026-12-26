//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The contract bounds `i` by the length of the array, not by the length its type gives.

#[thrust_macros::requires(i <= (*a).len())]
#[thrust_macros::ensures(true)]
fn f<const N: usize>(a: &[i64; N], i: usize) -> i64 {
    let get = |j: usize| a[j];
    get(i)
}

fn main() {}
