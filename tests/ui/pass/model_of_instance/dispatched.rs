//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `fail/model_of_instance/dispatched.rs`, where the value is one taken at the instance.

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

trait Take: Sized {
    #[thrust::callable]
    fn take(id: Id<Self>);
}

impl Take for Number {
    fn take(id: Id<Number>) {
        needs(&id);
    }
}

#[thrust::callable]
fn give<X: Take>(id: Id<X>) {
    X::take(id);
}

#[thrust::callable]
fn outer<X: Take>(id: Id<X>) {
    give(id);
}

fn main() {
    outer(Id(Number(1)));
}
