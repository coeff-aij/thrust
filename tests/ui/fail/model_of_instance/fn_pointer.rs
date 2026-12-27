//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The function pointer gives an `Id<X>`, which its user has as an `Id<Number>`.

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

fn id<X>(x: X) -> Id<X> {
    Id(x)
}

#[thrust::callable]
fn get<X>() -> fn(X) -> Id<X> {
    id::<X>
}

fn main() {
    let f = get::<Number>();
    needs(&f(Number(-1)));
}
