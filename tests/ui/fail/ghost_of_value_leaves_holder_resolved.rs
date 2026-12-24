//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// The ghosts here hold no `&mut`. So the drop of a value that holds one resolves its `&mut`, also
// where the written model of the value has another shape than its fields and where the logic has no
// type for one of them.
use std::mem::MaybeUninit;

use thrust_macros::{ensures, ghost, requires};
use thrust_models::model::{Int, Mut};
use thrust_models::{Ghost, Model};

struct Counted<'a> {
    at: &'a mut i64,
    _count: Ghost<i64>,
    _spare: MaybeUninit<i64>,
}

impl<'a> Model for Counted<'a> {
    type Ty = Mut<Int>;
}

#[thrust::trusted]
#[requires(true)]
#[ensures(result == at)]
fn counted<'a>(at: &'a mut i64, count: Ghost<i64>) -> Counted<'a> {
    Counted {
        at,
        _count: count,
        _spare: MaybeUninit::uninit(),
    }
}

fn main() {
    let mut n: i64 = 3;
    let count: Ghost<i64> = ghost!(|n: i64| -> i64 { n });
    {
        let _counted = counted(&mut n, count);
    }
    assert!(n == 4); // it is 3
}
