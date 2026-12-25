//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `g` has no contract and is analyzed at the caller's const parameters, which name the lengths in
// the other order: `x` is as long as `A`.

fn g<const A: usize, const B: usize>(x: &[i64; A], y: &[i64; B], i: usize) -> i64 {
    if i < B {
        x[i]
    } else {
        y.len() as i64
    }
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn f<const N: usize, const M: usize>(a: &[i64; N], b: &[i64; M], i: usize) -> i64 {
    g::<M, N>(b, a, i)
}

fn main() {}
