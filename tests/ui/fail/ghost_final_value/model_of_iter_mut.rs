//@no-rustfix
//@compile-flags: -C debug-assertions=off
// `slice::IterMut` holds its `&mut` as a pointer and a `PhantomData`, so the model has a final value.
use std::slice::IterMut;
use thrust_macros::{ensures, ghost, requires};
use thrust_models::model::{Int, Seq};
use thrust_models::{Ghost, Model};

struct Slots<'a>(IterMut<'a, Ghost<Int>>);

impl<'a> Model for Slots<'a> { //~ ERROR: has no `model::Mut<_>` or `model::Final<_>`
    type Ty = (Seq<Int>, Seq<Int>);
}

#[thrust::trusted]
#[requires(true)]
#[ensures(result.0 == *r && result.1 == !r)]
fn slots<'a>(r: &'a mut Vec<Ghost<Int>>) -> Slots<'a> {
    Slots(r.iter_mut())
}

#[thrust::trusted]
#[requires(s.0.len() > 0)]
#[ensures(s.1[0] == x)]
fn set_first<'a>(mut s: Slots<'a>, x: Ghost<Int>) {
    *s.0.next().unwrap() = x;
}

fn main() {
    let mut v: Vec<Ghost<Int>> = vec![ghost!(0)];
    let s = slots(&mut v);
    let next = ghost!(|s: Slots| -> Int { s.1[0] + 1 });
    set_first(s, next);
    assert!(false);
}
