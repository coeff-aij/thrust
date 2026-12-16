//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -C opt-level=1
//@rustc-env: THRUST_OPTIMIZED_MIR=1
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};
#[thrust::trusted]
#[requires(true)]
#[ensures((*result).len() == 3 && (*result)[0] == 10 && (*result)[1] == 20 && (*result)[2] == 30)]
fn slice() -> &'static [i32] {
    unimplemented!()
}

fn last(slice: &[i32]) -> i32 {
    slice[slice.len() - 1]
}

fn main() {
    let slice = slice();
    assert!(last(slice) == 20);
}
