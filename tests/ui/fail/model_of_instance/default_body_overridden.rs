//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The body of the trait method is not what the call runs: the instance overrides it.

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
    fn take(_: Id<Self>) {}
}

impl Take for Number {
    #[thrust::callable]
    fn take(id: Id<Number>) {
        needs(&id);
    }
}

#[thrust::callable]
fn give<X: Take>(x: X) {
    X::take(Id(x));
}

fn main() {
    give(Number(-1));
}
