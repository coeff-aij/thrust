//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `fail/model_of_instance/fn_pointer.rs`, where the function gives the value it takes.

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

fn same<X>(id: Id<X>) -> Id<X> {
    id
}

#[thrust::callable]
fn get<X>() -> fn(Id<X>) -> Id<X> {
    same::<X>
}

fn main() {
    let f = get::<Number>();
    needs(&f(Id(Number(1))));
}
