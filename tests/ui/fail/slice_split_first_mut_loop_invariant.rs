//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, invariant, requires};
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
        invariant!(|sl: &mut [i32], s: &mut [i32]|
            ((!s).len() == (*s).len() && ((!s).len() == 0 || (!s)[0] == 0))
            ==> ((*sl).len() == 2 && (*sl)[0] == 0));
        *first = 0;
        s = rest;
    }
    assert!(sl[0] != 0);
}

fn main() {}
