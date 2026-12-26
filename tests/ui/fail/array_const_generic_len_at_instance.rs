//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@rustc-env: THRUST_PER_INSTANCE_GENERICS=1

// The body is analyzed at `N = 2`, where the type of the array names no const parameter.

#[thrust_macros::requires(i <= N)]
#[thrust_macros::ensures(result == (*a)[i])]
fn f<const N: usize>(a: &[i64; N], i: usize) -> i64 {
    a[i]
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn g() {
    f(&[4, 5], 1);
}

fn main() {}
