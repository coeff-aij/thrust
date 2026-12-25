//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The model of `Index` and of `Entry` has `Int` for a `usize`: every value of the field is one of
// the model, so the field is read and borrowed through the model, once the model's value is shown not
// to be negative.
use thrust_macros::{ensures, requires};
use thrust_models::{model::Int, Model};

struct Index(usize);

impl Model for Index {
    type Ty = Int;
}

const FIRST: Index = Index(1);

struct Entry {
    index: Index,
    key: usize,
}

impl Model for Entry {
    type Ty = (<Index as Model>::Ty, Int);
}

#[requires(*index >= 0)]
#[ensures(*result == *index && !result == !index)]
fn inner(index: &mut Index) -> &mut usize {
    &mut index.0
}

#[requires((*entry).0 >= 0 && (*entry).1 >= 0)]
#[ensures(!entry == ((*entry).1, (*entry).1))]
fn reset(entry: &mut Entry) {
    *inner(&mut entry.index) = entry.key;
}

fn main() {
    let mut entry = Entry {
        index: FIRST,
        key: 5,
    };
    reset(&mut entry);
    assert!(entry.index.0 == 5);
}
