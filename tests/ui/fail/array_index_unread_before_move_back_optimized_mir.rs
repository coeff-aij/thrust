//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -C opt-level=2
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@rustc-env: THRUST_OPTIMIZED_MIR=1

// At the check of `b[i]`, `t.0` is moved out.

#[thrust_macros::requires(i <= 2)]
#[thrust_macros::ensures(true)]
fn f(t: ([Box<i64>; 2], i64), b: &[i64; 2], i: usize) -> i64 {
    let mut t = t;
    let u = t.0;
    let _ = b[i];
    t.0 = u;
    *t.0[i]
}

fn main() {}
