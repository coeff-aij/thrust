//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// The twin of `pass/trust/trusted_pre_fn_per_instance.rs`: `t`'s `requires` states `pre!(g(x))` at
// `T = i32` only. The call `t(true, 0)` discharges nothing of `g`, so `g` must accept every
// argument there, whatever the call at `i32` states.
use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;

fn g(x: i32) {
    assert!(x > 0)
}

trait Guard
where
    Self: Model,
{
    #[predicate]
    fn allows(self, x: i32) -> bool;
}

impl Guard for i32 {
    #[predicate]
    fn allows(self, x: i32) -> bool {
        thrust_macros::pre!(g(x))
    }
}

impl Guard for bool {
    #[predicate]
    fn allows(self, x: i32) -> bool {
        true
    }
}

#[thrust::trusted]
#[requires(T::allows(t, x))]
#[ensures(true)]
fn t<T: Guard>(t: T, x: i32) {
    g(x)
}

fn main() {
    t(1i32, 1);
    t(true, 0);
}
