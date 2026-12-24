//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The prophecy pair of a `&mut [T]` at a type parameter element type, and the call site that
// instantiates it.

use thrust_macros::{ensures, requires};
#[requires((*s).len() > 0)]
#[ensures((!s)[0] == v && (!s).len() == (*s).len())]
fn set_head<T>(s: &mut [T], v: T)
{
    *s.last_mut().unwrap() = v;
}

#[thrust::trusted]
#[requires(true)]
#[ensures((*result).len() == 2)]
fn slice() -> &'static mut [i64] {
    unimplemented!()
}

fn main() {
    let s = slice();
    set_head(s, 5);
    assert!(s[0] == 5);
}
