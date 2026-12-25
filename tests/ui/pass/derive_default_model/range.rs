//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The model of `Id` has the range of a `u64` for its field, whose default is 1: the body of the
// derived `default` is checked against it.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = (<i64 as Model>::Ty,);
}

impl Default for Number {
    #[requires(true)]
    #[ensures(result.0 == 1)]
    fn default() -> Self {
        Number(1)
    }
}

#[derive(Default)]
struct Id(Number);

impl Model for Id {
    type Ty = ((<u64 as Model>::Ty,),);
}

#[requires((*id).0.0 >= 0)]
#[ensures(true)]
fn needs(id: &Id) {}

fn main() {
    let id = Id::default();
    needs(&id);
}
