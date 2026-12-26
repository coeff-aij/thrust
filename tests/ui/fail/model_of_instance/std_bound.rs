//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// std's `Default` of a tuple runs the one of `Id<Number>`, whose model has the range of a `u64`: the derived
// `default` of `Id<X>` is checked at `X = Number`.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = (<i64 as Model>::Ty,);
}

impl Default for Number {
    fn default() -> Self {
        Number(-1)
    }
}

#[derive(Default)]
struct Id<X>(X);

impl Model for Id<Number> {
    type Ty = ((<u64 as Model>::Ty,),);
}

#[requires((*id).0.0 >= 0)]
#[ensures(true)]
fn needs(id: &Id<Number>) {}

fn main() {
    let pair: (Id<Number>, i64) = Default::default();
    needs(&pair.0);
}
