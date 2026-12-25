//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// No finite formula states the facts of a recursive enum's integers, so what a ghost term computes is
// checked in the parts of the term: what it takes from a variable has its facts.

use thrust_macros::{ensures, ghost, requires};
use thrust_models::{model::Seq, Ghost, Model};

type UInt = <u64 as Model>::Ty;

#[derive(Clone, Copy)]
enum List<'a, T> {
    Nil,
    Cons(T, &'a List<'a, T>),
}

impl<'a, T: Model> Model for List<'a, T>
where
    T::Ty: 'a,
{
    type Ty = List<'a, T::Ty>;
}

#[requires(z >= 1)]
#[ensures(true)]
fn terms<'a>(z: u64, l: List<'a, u64>) {
    let _taken: Ghost<List<u64>> = ghost!(|l: List<u64>| -> List<u64> { l });
    let _made: Ghost<List<u64>> = ghost!(|z: u64, l: List<u64>| -> List<u64> {
        List::Cons(z - 1, &l)
    });
    let empty: Ghost<Seq<List<UInt>>> = ghost!(|| -> Seq<List<UInt>> { Seq::empty() });
    let _pushed: Ghost<Seq<List<UInt>>> =
        ghost!(|empty: Ghost<Seq<List<UInt>>>, l: List<u64>| -> Seq<List<UInt>> { empty.push(l) });
}

fn main() {}
