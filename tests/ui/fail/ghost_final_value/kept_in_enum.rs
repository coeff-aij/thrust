//@no-rustfix
//@compile-flags: -C debug-assertions=off
// The ghost keeps a borrow of the enum that holds the ghost: stored through that borrow, the final
// value would be a part of itself.
use thrust_macros::ghost;
use thrust_models::{Ghost, Model};

enum Kept<'a> { //~ ERROR: holds itself through a `Ghost` and a `&mut`
    Nothing,
    Borrow(Ghost<&'a mut Kept<'a>>),
}

impl<'a> Model for Kept<'a> {
    type Ty = Self;
}

fn main() {
    let mut kept = Kept::Nothing;
    let k = &mut kept;
    *k = Kept::Borrow(ghost!(|k: &mut Kept| -> &mut Kept { k }));
    assert!(false);
}
