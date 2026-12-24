//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `pre!((*f)(..))` names the closure behind the `&mut`; rustc reads the parentheses as unneeded.
#![allow(unused_parens)]

use thrust_macros::{ensures, requires};
use thrust_models::model::Mut;

// The closure's inferred precondition is a goal at the call (`pre!` of the argument given),
// and the closure body needs its argument non-negative: the call at a negative argument fails.
#[requires(thrust_macros::pre!((*f)(x)))]
#[ensures(thrust_macros::hist_inv!(*f, !f))]
#[ensures(thrust_macros::post!(Mut::new(*f, !f)(x), result))]
fn apply<F: FnMut(i64) -> i64>(f: &mut F, x: i64) -> i64 {
    f(x)
}

fn main() {
    let mut cnt: i64 = 0;
    let mut c = |x: i64| -> i64 {
        assert!(x >= 0);
        cnt += 1;
        x + 1
    };
    let _r = apply(&mut c, -1);
}
