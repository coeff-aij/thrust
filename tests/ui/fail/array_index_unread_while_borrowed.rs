//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// At the check of `b[i]`, `t.0` is mutably borrowed.

#[thrust_macros::requires(i <= 2)]
#[thrust_macros::ensures(i != 0 || result == 5)]
fn f(t: &mut ([i64; 2], i64), b: &[i64; 2], i: usize) -> i64 {
    let r = &mut t.0;
    let _ = b[i];
    r[0] = 5;
    t.0[i]
}

fn main() {}
