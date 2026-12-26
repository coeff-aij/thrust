//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The `Model` of the instance is written for an associated type that is it.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = (<i64 as Model>::Ty,);
}

struct Id<X>(X);

trait To {
    type Out;
}

impl To for Number {
    type Out = Id<Number>;
}

impl Model for <Number as To>::Out {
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
    needs(&make(Number(-1)));
}
