//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The closure is checked over `X`, and its result is an `Id<Number>` at the call, whose `Model` states
// that it holds no negative number.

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
fn wrap<X>(x: Option<X>) -> Option<Id<X>> {
    x.map(|x: X| Id(x))
}

#[requires(true)]
#[ensures(true)]
fn any<X: Model>(x: Option<X>) -> bool {
    x.map(|_: X| true).is_some()
}

fn main() {
    any(Some(Number(-1)));
    if let Some(id) = wrap(Some(Number(-1))) {
        needs(&id);
    }
}
