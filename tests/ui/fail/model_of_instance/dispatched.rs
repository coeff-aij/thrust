//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// `give` hands an `Id<X>`, checked over `X`, to the impl of `X = Number`, which takes an `Id<Number>` to hold
// no negative number. `outer` calls it at its own parameter, and has no `Id` itself.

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
fn give<X: Take>(x: X) {
    X::take(Id(x));
}

#[thrust::callable]
fn outer<X: Take>(x: X) {
    give(x);
}

fn main() {
    outer(Number(-1));
}
