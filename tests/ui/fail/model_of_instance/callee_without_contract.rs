//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// `inner` has no contract, so its body is analyzed as a part of `outer`, and nothing checks it alone at
// `X = Number`, where it hands an `Id<X>` to an impl.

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

fn inner<X: Take>(x: X) {
    X::take(Id(x));
}

#[thrust::callable]
fn outer<X: Take>(x: X) {
    inner(x);
}

fn main() {
    outer(Number(-1));
}
