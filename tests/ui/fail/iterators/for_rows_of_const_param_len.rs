//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/iterators/for_rows_of_const_param_len.rs`: `N` may be 0.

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
    assert!(N >= 1);
}

fn main() {}
