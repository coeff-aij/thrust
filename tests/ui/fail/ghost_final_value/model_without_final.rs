//@no-rustfix
//@compile-flags: -C debug-assertions=off
// The model gives the final value as an `Int`, so a ghost could read it with no `!`.
use thrust_macros::{ensures, ghost};
use thrust_models::model::Int;
use thrust_models::{Ghost, Model};

struct Slot<'a>(&'a mut Ghost<Int>);

impl<'a> Model for Slot<'a> { //~ ERROR: has no `model::Mut<_>` or `model::Final<_>`
    type Ty = (Int, Int);
}

#[thrust::trusted]
#[ensures(result == (*r, !r))]
fn slot<'a>(r: &'a mut Ghost<Int>) -> Slot<'a> {
    Slot(r)
}

#[thrust::trusted]
#[ensures(*result == slot.0 && !result == slot.1)]
fn content<'a>(slot: Slot<'a>) -> &'a mut Ghost<Int> {
    slot.0
}

fn main() {
    let mut g: Ghost<Int> = ghost!(0);
    let s = slot(&mut g);
    let next = ghost!(|s: Slot| -> Int { s.1 + 1 });
    *content(s) = next;
    assert!(false);
}
