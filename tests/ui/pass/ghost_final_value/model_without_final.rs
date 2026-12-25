//@check-pass
//@compile-flags: -C debug-assertions=off
// The model gives the final value the type that says so, and the ghost reads the current one.
use thrust_macros::{ensures, ghost, proof_assert};
use thrust_models::model::{Final, Int};
use thrust_models::{Ghost, Model};

struct Slot<'a>(&'a mut Ghost<Int>);

impl<'a> Model for Slot<'a> {
    type Ty = (Int, Final<Int>);
}

#[thrust::trusted]
#[ensures(result.0 == *r && !result.1 == !r)]
fn slot<'a>(r: &'a mut Ghost<Int>) -> Slot<'a> {
    Slot(r)
}

#[thrust::trusted]
#[ensures(*result == slot.0 && !result == !slot.1)]
fn content<'a>(slot: Slot<'a>) -> &'a mut Ghost<Int> {
    slot.0
}

fn main() {
    let mut g: Ghost<Int> = ghost!(0);
    let s = slot(&mut g);
    let next = ghost!(|s: Slot| -> Int { s.0 + 1 });
    *content(s) = next;
    proof_assert!(|g: Ghost<Int>| g == 1);
}
