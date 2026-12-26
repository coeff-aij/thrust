//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `fail/model_of_instance/associated_type.rs`, where the results are values taken at the instance.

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

struct Pair<X>(Id<X>, X);

impl<X> std::ops::Neg for Pair<X> {
    type Output = Id<X>;

    #[thrust::callable]
    fn neg(self) -> Self::Output {
        self.0
    }
}

trait Wrap {
    type Out;
}

impl<X> Wrap for X {
    type Out = Id<X>;
}

#[thrust::callable]
fn same<X>(id: Id<X>) -> <X as Wrap>::Out {
    id
}

fn main() {
    needs(&-Pair(Id(Number(1)), Number(1)));
    needs(&same(Id(Number(1))));
}
