//@check-pass
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The ghosts of a `for` loop, the elements produced so far for one, hold arrays of the length `N`.

use thrust_macros::{ensures, requires};

#[requires(true)]
#[ensures(true)]
fn over_slice<const N: usize>(rows: &[[i64; N]]) {
    for _row in rows {}
}

#[requires(true)]
#[ensures(true)]
fn over_vec<const N: usize>(rows: &Vec<[i64; N]>) {
    for _row in rows {}
    assert!(N >= 0);
}

fn main() {}
