//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `fail/model_of_instance/closure_result.rs`, where the value is one taken at the instance.

use thrust_macros::{ensures, requires};
use thrust_models::{forall, Model};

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

#[requires(
    thrust_macros::pre!(f(x))
    && forall(|y: <B as Model>::Ty| thrust_macros::post!(f(x), y) ==> thrust_macros::pre!(g(y)))
)]
#[ensures(true)]
fn then<A, B, F: Fn(A) -> B, G: Fn(B)>(x: A, f: F, g: G) {
    g(f(x));
}

#[thrust::callable]
fn outer<X: Take>(id: Id<X>) {
    then(id, |id: Id<X>| id, X::take);
}

fn main() {
    outer(Id(Number(1)));
}
