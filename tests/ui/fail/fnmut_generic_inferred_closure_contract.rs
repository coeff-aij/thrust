//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::{Closure, Mut}};

// A closure without a written contract at an `FnMut`-bounded, hist_inv-specified parameter:
// its contract is inferred, so the instantiated `pre!`/`post!` name unknowns. Horn-shaped:
// `pre!` only in the requires (a goal at the call), `post!` and `hist_inv!` only positively in
// the ensures (assumed at the call).
#[requires(forall(|c: Closure<F>, y: i64| thrust_macros::pre!(c(y))))]
#[ensures(thrust_macros::hist_inv!(*f, !f))]
#[ensures(thrust_macros::post!(Mut::new(*f, !f)(x), result))]
fn apply<F: FnMut(i64) -> i64>(f: &mut F, x: i64) -> i64 {
    f(x)
}

fn main() {
    let mut cnt: i64 = 0;
    let mut c = |x: i64| -> i64 {
        cnt += 1;
        x + 1
    };
    let r = apply(&mut c, 1);
    assert!(r == 3);
}
