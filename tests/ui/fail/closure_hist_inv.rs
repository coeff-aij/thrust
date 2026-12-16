//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

use thrust_macros::{closure, ensures, requires};
use thrust_models::{exists, forall, model::{Closure, Mut}};

// `call_twice` hides the state between the calls, so the caller learns the final value of
// `cnt` only through `hist_inv!`, which at this closure keeps the borrow's prophecy. The call
// uses `call_twice`'s analysis over `F`, which calls `f` only under the `requires`.
#[requires(forall(|c: Closure<F>| thrust_macros::pre!(c())))]
#[ensures(exists(|g|
    thrust_macros::hist_inv!(*f, g) && thrust_macros::post!(Mut::new(g, !f)(), ())))]
fn call_twice<F: FnMut()>(f: &mut F) {
    f();
    f();
}

fn main() {
    let mut cnt: i64 = 0;
    let mut c = closure!(
        captures(cnt: &mut &mut i64),
        ensures(*(!cnt) == 7),
        ensures(!(!cnt) == !(*cnt)),
        || -> () { cnt = 7; },
    );
    call_twice(&mut c);
    assert!(cnt == 8);
}
