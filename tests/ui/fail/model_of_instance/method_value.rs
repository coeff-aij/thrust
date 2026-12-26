//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// A method whose contract is that of its trait is passed as a function.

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

trait Make<X>: Sized {
    #[thrust::callable]
    fn make(x: X) -> Self;
}

impl<X> Make<X> for Id<X> {
    fn make(x: X) -> Self {
        Id(x)
    }
}

#[requires((*v).0.0 >= 0)]
#[ensures(true)]
fn needs(v: &Id<Number>) {}

fn main() {
    let id = Some(Number(-1)).map(<Id<Number> as Make<Number>>::make);
    if let Some(id) = id {
        needs(&id);
    }
}
