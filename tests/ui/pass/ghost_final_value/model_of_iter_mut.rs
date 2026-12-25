//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `slice::IterMut` holds its `&mut` as a pointer and a `PhantomData`, so the model has a final value.
use std::slice::IterMut;
use thrust_macros::{ensures, ghost, proof_assert, requires};
use thrust_models::model::{Final, Int, Seq};
use thrust_models::{Ghost, Model};

struct Slots<'a>(IterMut<'a, Ghost<Int>>);

impl<'a> Model for Slots<'a> {
    type Ty = (Seq<Int>, Final<Seq<Int>>);
}

#[thrust::trusted]
#[requires(true)]
#[ensures(result.0 == *r && !result.1 == !r)]
fn slots<'a>(r: &'a mut Vec<Ghost<Int>>) -> Slots<'a> {
    Slots(r.iter_mut())
}

#[thrust::trusted]
#[requires(s.0.len() > 0)]
#[ensures((!s.1)[0] == x)]
fn set_first<'a>(mut s: Slots<'a>, x: Ghost<Int>) {
    *s.0.next().unwrap() = x;
}

fn main() {
    let mut v: Vec<Ghost<Int>> = vec![ghost!(0)];
    let s = slots(&mut v);
    let next = ghost!(|s: Slots| -> Int { s.0[0] + 1 });
    set_first(s, next);
    proof_assert!(|v: Vec<Ghost<Int>>| v[0] == 1);
}
