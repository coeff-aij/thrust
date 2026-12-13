//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A `for` over `it.by_ref()` whose invariant names the history: the ghost `iter_old` holds the
// `&mut`, and its death at the loop's exit does not resolve the borrow `it` is under, which the
// loop's iterator resolves when it dies. The invariant is partial, so the inferred part relates
// `it` to the reference.
// Fail twin: the range is drained to its end.

use core::ops::Range;
use thrust_macros::{ensures, requires};
use thrust_models::model::{Int, Seq};
use thrust_models::Ghost;

#[requires(true)]
#[ensures(true)]
fn drain() {
    let mut it = 0..3i64;
    for _x in it.by_ref() {
        thrust_macros::partial_invariant!(|
            iter: &mut Range<i64>,
            iter_old: Ghost<&mut Range<i64>>,
            produced: Ghost<Seq<Int>>
        |
            (*iter_old).start == 0 && (*iter_old).end == 3);
    }
    assert!(it.start == 2);
}

fn main() {}
