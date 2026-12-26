//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// `reset` makes the index the key, which is 5.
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
    assert!(entry.index.0 == 1);
}
