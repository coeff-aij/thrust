//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
//@rustc-env: THRUST_SOLVER_TIMEOUT_SECS=180
// slow: no answer in 4 of 4 runs of 180 s, refuted in 18 and 20 s in 2 of 18 runs of 60 s; the features by default: fail/slice_split_first_loop.rs, fail/slice_split_first_mut.rs, fail/slice_split_first_mut_loop_invariant.rs

use thrust_macros::{ensures, requires};
#[thrust::trusted]
#[requires(true)]
#[ensures((*result).len() == 2 && (*result)[0] == 10 && (*result)[1] == 20)]
fn slice() -> &'static mut [i32] {
    unimplemented!()
}

#[thrust::callable]
fn check() {
    let sl = slice();
    let mut s = &mut *sl;
    while let Some((first, rest)) = s.split_first_mut() {
        *first = 0;
        s = rest;
    }
    assert!(sl[0] != 0);
}

fn main() {}
