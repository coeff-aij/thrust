//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// One method bounds the impl's parameter by `Fn` and another by `FnMut`: each reads the contract
// of the bound it states.
use thrust_macros::{context, ensures, requires};
use thrust_models::{forall, model::{Closure, Mut}};

struct W<F>(F);

#[context]
impl<F> W<F> {
    #[requires(thrust_macros::pre!(f()))]
    #[ensures(thrust_macros::post!(f(), result))]
    fn call(f: &F) -> i64
    where
        F: Fn() -> i64,
    {
        f()
    }

    #[requires(forall(|c: Closure<F>| thrust_macros::pre!(c())))]
    #[ensures(thrust_macros::hist_inv!(*f, !f))]
    #[ensures(thrust_macros::post!(Mut::new(*f, !f)(), result))]
    fn call_mut(f: &mut F) -> i64
    where
        F: FnMut() -> i64,
    {
        f()
    }
}

fn main() {
    let n: i64 = 3;
    let mut c = || n;
    let a = W::call(&c);
    let b = W::call_mut(&mut c);
    assert!(a == 3 && b == 4);
}
