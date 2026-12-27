//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The range of a `u64` that the model of `Id<Number>` states is not shown by the check of `make` over `X`,
// where `Id<X>` has no `Model`: the body is checked at `X = Number`.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = (<i64 as Model>::Ty,);
}

struct Id<X>(X);

impl Model for Id<Number> {
    type Ty = ((<u64 as Model>::Ty,),);
}

#[requires((*id).0.0 >= 0)]
#[ensures(true)]
fn needs(id: &Id<Number>) {}

#[thrust::callable]
fn make<X>(x: X) -> Id<X> {
    Id(x)
}

fn main() {
    let id = make(Number(-1));
    needs(&id);
}
