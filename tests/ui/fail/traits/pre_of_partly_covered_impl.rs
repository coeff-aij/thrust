//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The spec of `step` covers `T: Step<A>` only at `i64`, so over `A` a `pre!` of it is true, assuming that `step`
// accepts any argument at each instance. The impl's contract does, the spec, which `pre!` reads at `i64`,
// does not.

use thrust_macros::{ensures, pre, requires};
use thrust_models::Model;

trait Step<A> {
    fn step(x: i64) -> i64 {
        x
    }
}

#[thrust::extern_spec_fn]
#[requires(x > 0)]
#[ensures(true)]
fn _extern_spec_step<T: Step<i64> + Model>(x: i64) -> i64 {
    <T as Step<i64>>::step(x)
}

#[thrust_macros::context]
impl<A: Model> Step<A> for bool {
    #[requires(true)]
    #[ensures(true)]
    fn step(x: i64) -> i64 {
        0
    }
}

#[requires(true)]
#[ensures(pre!(<T as Step<A>>::step(x)))]
fn accepted<T: Step<A> + Model, A: Model>(x: i64) {}

fn main() {
    let x = -5;
    accepted::<bool, i64>(x);
    assert!(x > 0);
}
