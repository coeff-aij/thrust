//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// As `range.rs`, with a model for one instance of a generic struct: the derived `default` is
// checked at that instance.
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
struct Id<X>(X);

impl Model for Id<Number> {
    type Ty = ((<u64 as Model>::Ty,),);
}

#[requires((*id).0.0 >= 0)]
#[ensures(true)]
fn needs(id: &Id<Number>) {}

fn main() {
    let id: Id<Number> = Id::default();
    needs(&id);
}
