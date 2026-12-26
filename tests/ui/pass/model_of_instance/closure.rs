//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `fail/model_of_instance/closure.rs`, where the closure gives a value it is given; and a closure whose
// values have one model at every instance.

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
fn same<X>(id: Option<Id<X>>) -> Option<Id<X>> {
    id.map(|id: Id<X>| id)
}

#[requires(true)]
#[ensures(true)]
fn any<X: Model>(x: Option<X>) -> bool {
    x.map(|_: X| true).is_some()
}

fn main() {
    any(Some(Number(-1)));
    if let Some(id) = same(Some(Id(Number(1)))) {
        needs(&id);
    }
}
