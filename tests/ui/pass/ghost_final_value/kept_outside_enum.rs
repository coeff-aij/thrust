//@check-pass
//@compile-flags: -C debug-assertions=off
// A ghost of an enum that holds a `&mut` of another type, stored through another borrow.
use thrust_macros::{ghost, proof_assert};
use thrust_models::model::{Int, Mut};
use thrust_models::{Ghost, Model};

enum Slot {
    Empty,
    Full(Mut<Int>),
}

impl Model for Slot {
    type Ty = Self;
}

fn main() {
    let mut g: Ghost<Int> = ghost!(0);
    let mut slot: Ghost<Slot> = ghost!(|| -> Slot { Slot::Empty });
    let r = &mut g;
    let s = &mut slot;
    *s = ghost!(|r: &mut Ghost<Int>| -> Slot { Slot::Full(r) });
    *r = ghost!(1);
    proof_assert!(|slot: Ghost<Slot>| match slot {
        Slot::Full(kept) => !kept == 1,
        Slot::Empty => false,
    });
}
