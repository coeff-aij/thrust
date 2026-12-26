//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// A constant is built as a value is in a body: that the `Id`s are not negative, as their model says,
// is proved of the numbers written.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Id(i64);

impl Model for Id {
    type Ty = (<u64 as Model>::Ty,);
}

const IDS: [Id; 2] = [Id(0), Id(3)];
static MAYBE: Option<Id> = Some(Id(4));

#[requires(true)]
#[ensures((*id).0 >= 0)]
fn nonnegative(id: &Id) {}

fn main() {
    let ids = IDS;
    nonnegative(&ids[1]);
    if let Some(id) = &MAYBE {
        nonnegative(id);
    }
}
