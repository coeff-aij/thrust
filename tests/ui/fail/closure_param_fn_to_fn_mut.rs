//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An `Fn` parameter is handed to a function that calls it through `&mut`: the call keeps the
// state, and its postcondition is that of a call through `&` (Creusot's `fn_mut` law).
use thrust_macros::{ensures, requires};
use thrust_models::{forall, model::{Closure, Mut}};

#[requires(forall(|c: Closure<G>| thrust_macros::pre!(c())))]
#[ensures(thrust_macros::post!(Mut::new(*g, !g)(), result))]
fn call_mut<G: FnMut() -> i64>(g: &mut G) -> i64 {
    g()
}

#[requires(forall(|c: Closure<F>| thrust_macros::pre!(c())))]
#[ensures(thrust_macros::post!(f(), result) && *f == !f)]
fn call<F: FnMut() -> i64>(f: &mut F) -> i64 {
    call_mut(f)
}

fn main() {}
