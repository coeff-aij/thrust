//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// A ghost reads the current values of a `slice::IterMut`, and a statement also its final ones.
use core::slice::IterMut;
use thrust_macros::{ensures, ghost, proof_assert, requires};
use thrust_models::model::Int;
use thrust_models::Ghost;

#[requires((*v).len() == 1)]
#[ensures((!v)[0] == (*v)[0] + 1)]
fn next_of_item(v: &mut Vec<Ghost<Int>>) {
    let mut it = v.iter_mut();
    let g = ghost!(|it: IterMut<'_, Ghost<Int>>| -> Int { it.0[0] + 1 });
    if let Some(r) = it.next() {
        *r = g;
    }
    proof_assert!(|it: IterMut<'_, Ghost<Int>>, g: Ghost<Int>| (!it.1)[0] == g);
}

fn main() {}
