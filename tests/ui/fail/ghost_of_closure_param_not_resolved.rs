//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// A ghost of a closure in a tuple: dropping the tuple does not assume the closure resolved, which the
// `post!` of a state held as a value needs of the state the call left. Dropping the closure itself
// gives it.
// Fail twin: the closure is moved on, so only its ghost is dropped.

use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::Closure, Ghost};

#[requires(forall(|c: Closure<G>| thrust_macros::pre!(c())))]
#[ensures(thrust_macros::hist_inv!(g, g))]
fn again<G: FnMut() -> i64>(mut g: G) {
    g();
}

#[requires(forall(|c: Closure<F>| thrust_macros::pre!(c())))]
#[ensures(thrust_macros::hist_inv!(f, f))]
#[ensures(thrust_macros::post!(f(), result))]
fn call<F: FnMut() -> i64>(mut f: F) -> i64 {
    let r = f();
    let g: Ghost<F> = thrust_macros::ghost!(|f: F| -> F { f });
    let _t = (g, 0i64);
    again(f);
    r
}

fn main() {
    let mut n: i64 = 0;
    let c =
        #[thrust_macros::captures(n: &mut &mut i64)]
        #[requires(true)]
        #[ensures(*(!n) == *(*n) + 1 && result == *(*n) + 1)]
        #[ensures(!(!n) == !(*n))]
        || -> i64 {
            n += 1;
            n
        };
    let r = call(c);
    assert!(r == 1);
    assert!(n == 1);
}
