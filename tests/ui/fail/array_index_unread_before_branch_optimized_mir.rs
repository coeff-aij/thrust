//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@rustc-env: THRUST_OPTIMIZED_MIR=1

// The use of `a[i]` does not make the check of `b[i]` again, since it is not always reached.

#[thrust_macros::requires(i < 2 || !c)]
#[thrust_macros::ensures(true)]
fn f(a: &[i64; 2], b: &[i64; 2], i: usize, c: bool) -> i64 {
    let _ = b[i];
    if c {
        a[i]
    } else {
        0
    }
}

fn main() {}
