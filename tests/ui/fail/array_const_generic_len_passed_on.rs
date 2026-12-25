//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `g` has no contract and passes its const parameters on: the `A` of `h` is the length of `b`.

#[thrust_macros::requires(i < A)]
#[thrust_macros::ensures(result == (*x)[i])]
fn h<const A: usize, const B: usize>(x: &[i64; A], y: &[i64; B], i: usize) -> i64 {
    x[i]
}

fn g<const A: usize, const B: usize>(x: &[i64; A], y: &[i64; B], i: usize) -> i64 {
    h::<A, B>(x, y, i)
}

#[thrust_macros::requires(i < N)]
#[thrust_macros::ensures(result == (*b)[i])]
fn f<const N: usize, const M: usize>(a: &[i64; N], b: &[i64; M], i: usize) -> i64 {
    g::<M, N>(b, a, i)
}

fn main() {}
