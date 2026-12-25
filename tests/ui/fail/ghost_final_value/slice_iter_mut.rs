//@no-rustfix
//@compile-flags: -C debug-assertions=off
// The model of `slice::IterMut` keeps the slice's final value apart from the current one: the item
// written through the iterator would end as one more than itself.
use core::slice::IterMut;
use thrust_macros::{ghost, requires};
use thrust_models::model::Int;
use thrust_models::Ghost;

#[requires((*v).len() == 1)]
fn next_of_item(v: &mut Vec<Ghost<Int>>) {
    let mut it = v.iter_mut();
    let g = ghost!(|it: IterMut<'_, Ghost<Int>>| -> Int { (!it.1)[0] + 1 }); //~ ERROR: this `ghost!` reads the final value of a `&mut`
    if let Some(r) = it.next() {
        *r = g;
    }
    assert!(false);
}

fn main() {}
