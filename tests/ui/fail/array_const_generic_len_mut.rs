//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The array behind a `&mut` is as long as the const parameter when the borrow ends as well.

#[thrust_macros::requires(i < N)]
#[thrust_macros::ensures((!a).len() == N + 1)]
fn f<const N: usize>(a: &mut [i64; N], i: usize) {
    a[i] = 0;
}

fn main() {}
