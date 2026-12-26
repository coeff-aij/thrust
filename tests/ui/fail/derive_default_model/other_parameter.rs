//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The component at the place of the field `A` is the model of `B`, which may state more.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = (<i64 as Model>::Ty,);
}

impl Default for Number {
    #[thrust::callable]
    fn default() -> Self {
        Number(-1)
    }
}

struct Nat(u64);

impl Model for Nat {
    type Ty = (<u64 as Model>::Ty,);
}

impl Default for Nat {
    #[thrust::callable]
    fn default() -> Self {
        Nat(0)
    }
}

#[derive(Default)]
struct V<A, B>(A, PhantomData<B>);

impl<A: Model, B: Model> Model for V<A, B> {
    type Ty = (<B as Model>::Ty, ());
}

#[requires((*v).0.0 >= 0)]
#[ensures(true)]
fn needs(v: &V<Number, Nat>) {}

fn main() {
    let v = V::<Number, Nat>::default();
    needs(&v);
}
