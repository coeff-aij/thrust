//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// An adapter that keeps a ghost of the iterator it runs: dropping it resolves the `&mut` of the
// iterator, and not that of the iterator the ghost keeps.
// Fail twin: the value the ghost keeps would be the final one.

use thrust_macros::ghost;
use thrust_models::model::{Int, Mut};
use thrust_models::{Ghost, Model};

struct It<'a> {
    cur: &'a mut i64,
}

impl<'a> Model for It<'a> {
    type Ty = (Mut<Int>,);
}

struct Hist<'a> {
    it: It<'a>,
    old: Ghost<It<'a>>,
}

fn main() {
    let mut n: i64 = 0;
    let it = It { cur: &mut n };
    let old = ghost!(|it: It<'_>| -> It<'_> { it });
    let h = Hist { it, old };
    *h.it.cur = 5;
    assert!(n == 7);
}
