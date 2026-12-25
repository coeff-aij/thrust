//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `F` is bounded by `Fn` on the impl and by `FnMut` on the method: the call goes through `&`, so it
// reads the contract of the impl's bound and keeps the closure's state.
use thrust_models::{forall, model::Closure};

struct W<F>(F);

#[thrust_macros::context]
impl<F: Fn() -> i64> W<F> {
    #[thrust_macros::requires(forall(|c: Closure<F>| thrust_macros::pre!(c())))]
    #[thrust_macros::ensures(*f == !f)]
    fn call(f: &mut F) -> i64
    where
        F: FnMut() -> i64,
    {
        f()
    }
}

fn main() {}
