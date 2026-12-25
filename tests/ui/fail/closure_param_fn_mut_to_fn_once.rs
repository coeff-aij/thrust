//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An `FnMut` parameter is handed to a function that calls it by value: that call is a call through
// `&mut` to the consumed state, whose final state is dropped (Creusot's `fn_mut_once` law).
use thrust_macros::{ensures, requires};
use thrust_models::{exists, forall, model::{Closure, Mut}};

#[requires(thrust_macros::pre!(g()))]
#[ensures(thrust_macros::post!(g(), result))]
fn call_once<G: FnOnce() -> i64>(g: G) -> i64 {
    g()
}

#[requires(forall(|c: Closure<F>| thrust_macros::pre!(c())))]
#[ensures(exists(|h| thrust_macros::post!(Mut::new(f, h)(), result + 1)))]
fn consume<F: FnMut() -> i64>(f: F) -> i64 {
    call_once(f)
}

#[requires(forall(|c: Closure<F>| thrust_macros::pre!(c())))]
#[ensures(thrust_macros::post!(f(), result))]
fn consume_post_by_value<F: FnMut() -> i64>(f: F) -> i64 {
    call_once(f)
}

fn main() {}
