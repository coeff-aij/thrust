//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `pre!((*f)(..))` names the closure behind the `&mut`; rustc reads the parentheses as unneeded.
#![allow(unused_parens)]

use thrust_macros::{ensures, requires};
use thrust_models::model::Mut;

// `closure_fnmut_exit_slot_requires` with the closure's contract left to inference: the call
// reuses the generic analysis, and the closure returns 1.
#[requires(thrust_macros::pre!((*f)()))]
#[ensures(thrust_macros::hist_inv!(*f, !f))]
#[ensures(thrust_macros::post!(Mut::new(*f, !f)(), result))]
fn apply<F: FnMut() -> i64>(f: &mut F) -> i64 {
    f()
}

fn main() {
    let mut cnt: i64 = 0;
    let mut c = || -> i64 {
        cnt += 1;
        cnt
    };
    let r = apply(&mut c);
    assert!(r == 100);
}
