//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `call_once` has no contract, so its body is analyzed at the caller's `F`: its call by value of an
// `FnMut` parameter borrows the state it consumes.
use thrust_macros::{ensures, requires};
use thrust_models::{exists, forall, model::{Closure, Mut}};

fn call_once<G: FnOnce() -> i64>(g: G) -> i64 {
    g()
}

#[requires(forall(|c: Closure<F>| thrust_macros::pre!(c())))]
#[ensures(exists(|h| thrust_macros::post!(Mut::new(f, h)(), result + 1)))]
fn consume<F: FnMut() -> i64>(f: F) -> i64 {
    call_once(f)
}

fn main() {}
