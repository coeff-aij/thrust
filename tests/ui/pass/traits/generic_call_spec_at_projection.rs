//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The spec of `step` over every `A` covers `Step<T::Of>` in `one` and `Step<i64>` at `bool`.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

trait Unit {
    type Of: Model;
}

trait Step<A> {
    fn step(x: i64) -> i64 {
        1
    }
}

#[thrust::extern_spec_fn]
#[requires(true)]
#[ensures(result == 1)]
fn _extern_spec_step<T: Step<A> + Model, A: Model>(x: i64) -> i64 {
    <T as Step<A>>::step(x)
}

impl Unit for bool {
    type Of = i64;
}

impl Step<i64> for bool {
    fn step(x: i64) -> i64 {
        1
    }
}

#[requires(true)]
#[ensures(result == 1)]
fn one<T: Unit + Step<<T as Unit>::Of> + Model>(x: i64) -> i64 {
    <T as Step<<T as Unit>::Of>>::step(x)
}

fn main() {
    assert!(one::<bool>(0) == 1);
}
