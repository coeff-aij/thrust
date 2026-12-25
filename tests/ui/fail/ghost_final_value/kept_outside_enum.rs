//@no-rustfix
//@compile-flags: -C debug-assertions=off
// No type holds itself through a ghost here, but a `Ghost<List>` is a `List` in the logic: the final
// value of `r` would be a list whose tail it is.
use thrust_macros::ghost;
use thrust_models::model::Mut;
use thrust_models::{Ghost, Model};

enum List {
    Nil,
    Cons(Mut<List>),
}

impl Model for List {
    type Ty = Self;
}

fn main() {
    let mut g: Ghost<List> = ghost!(|| -> List { List::Nil }); //~ ERROR: may keep a value whose type holds itself through a `&mut`
    let r = &mut g;
    *r = ghost!(|r: &mut Ghost<List>| -> List { List::Cons(r) });
    assert!(false);
}
