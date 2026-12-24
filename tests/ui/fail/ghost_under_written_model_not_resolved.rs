//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// A struct with a written `Model` of another shape than its fields: where its ghost is in the model is
// not known, and dropping the struct resolves nothing of it.
// Fail twin: the value the ghost keeps would be the final one.

use thrust_macros::ghost;
use thrust_models::model::{Int, Mut};
use thrust_models::{Ghost, Model};

struct S<'a> {
    old: (Ghost<&'a mut i64>, i64),
    k: i64,
}

impl<'a> Model for S<'a> {
    type Ty = (Mut<Int>, Int);
}

fn main() {
    let mut n: i64 = 0;
    let p = &mut n;
    let g: Ghost<&mut i64> = ghost!(|p: &mut i64| -> &mut i64 { p });
    *p = 5;
    let _s = S { old: (g, 1), k: 1 };
    assert!(n == 7);
}
