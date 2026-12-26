//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// A derived `Clone` or `PartialEq` of a struct whose model has the range of a `u64` for its `i64`: the
// clone is the value of `*self`, which is in that range, and equal models are equal fields.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[derive(Clone, PartialEq)]
struct Id(i64);

impl Model for Id {
    type Ty = <u64 as Model>::Ty;
}

#[derive(Clone, PartialEq)]
struct Entry {
    id: i64,
    size: i64,
}

impl Model for Entry {
    type Ty = (<u64 as Model>::Ty, <i64 as Model>::Ty);
}

#[requires((*entry).0 >= 0)]
#[ensures(true)]
fn needs(entry: &Entry) {}

fn main() {
    let id = Id(3);
    assert!(id.clone() == id);
    let entry = Entry { id: 1, size: -1 };
    let copy = entry.clone();
    needs(&copy);
    assert!(copy == entry);
    assert!(copy != Entry { id: 2, size: -1 });
}
