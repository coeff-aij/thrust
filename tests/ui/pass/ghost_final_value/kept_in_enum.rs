//@check-pass
//@compile-flags: -C debug-assertions=off
// A ghost keeps a whole borrow, in an enum that is stored through another borrow; its final value
// is that of the variable it borrows.
use thrust_macros::{ghost, proof_assert};
use thrust_models::model::Int;
use thrust_models::{Ghost, Model};

enum Kept<'a> {
    Nothing,
    Borrow(Ghost<&'a mut Ghost<Int>>),
}

impl<'a> Model for Kept<'a> {
    type Ty = Self;
}

fn main() {
    let mut g: Ghost<Int> = ghost!(0);
    let mut kept = Kept::Nothing;
    let r = &mut g;
    let k = &mut kept;
    *k = Kept::Borrow(ghost!(|r: &mut Ghost<Int>| -> &mut Ghost<Int> { r }));
    *r = ghost!(1);
    proof_assert!(|kept: Kept| match kept {
        Kept::Borrow(s) => !*s == 1,
        Kept::Nothing => false,
    });
}
