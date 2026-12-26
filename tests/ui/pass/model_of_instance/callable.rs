//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `fail/model_of_instance/callable.rs`, where the instance keeps the range. A generic method that calls
// itself is checked once, over its type parameter.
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
fn same<X>(id: Id<X>) -> Id<X> {
    id
}

trait Count {
    #[requires(true)]
    #[ensures(true)]
    fn count(&self, n: u32);
}

impl<X> Count for Id<X> {
    fn count(&self, n: u32) {
        if n > 0 {
            self.count(n - 1);
        }
    }
}

fn main() {
    let id = same(Id(Number(1)));
    id.count(3);
    needs(&id);
}
