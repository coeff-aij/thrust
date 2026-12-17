//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
use thrust_macros::{closure, ensures, requires};
use thrust_models::{forall, model::Closure};

#[requires(forall(|c: Closure<G>| thrust_macros::pre!(c())))]
#[ensures(thrust_macros::hist_inv!(g, g))]
fn again<G: FnMut() -> i64>(mut g: G) {
    g();
}

struct Holder<G> {
    g: G,
    k: i64,
}

// `f` is moved into a struct field, which is dropped: the state the call left is the final one.
#[requires(forall(|c: Closure<F>| thrust_macros::pre!(c())))]
#[ensures(thrust_macros::hist_inv!(f, f))]
#[ensures(thrust_macros::post!(f(), result))]
fn call<F: FnMut() -> i64>(mut f: F) -> i64 {
    let r = f();
    let _h = Holder { g: f, k: 0 };
    r
}

fn main() {
    let mut n: i64 = 0;
    let c = closure!(
        captures(n: &mut &mut i64),
        requires(true),
        ensures(*(!n) == *(*n) + 1 && result == *(*n) + 1),
        ensures(!(!n) == !(*n)),
        || -> i64 {
            n += 1;
            n
        },
    );
    let r = call(c);
    assert!(r == 1);
    assert!(n == 1);
}
