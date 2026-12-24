//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The final state `post!` of an `FnMut` closure held as a value ends in is dropped: the ghost among its
// captures is not resolved with it.
// Fail twin: the value the ghost keeps would be the final one.

use thrust_macros::{ensures, ghost, requires};
use thrust_models::Ghost;

#[requires(thrust_macros::pre!(f()))]
#[ensures(thrust_macros::post!(f(), result))]
fn call<F: FnMut() -> i64>(mut f: F) -> i64 {
    f()
}

fn main() {
    let mut n: i64 = 0;
    let p = &mut n;
    let g: Ghost<&mut i64> = ghost!(|p: &mut i64| -> &mut i64 { p });
    *p = 5;
    let mut c = 0i64;
    let f = move || -> i64 {
        let _h = g;
        c += 1;
        c
    };
    call(f);
    assert!(n == 7);
}
