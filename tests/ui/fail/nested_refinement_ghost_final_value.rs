//@compile-flags: -C debug-assertions=off

// `kept` may be the ghost of the borrow in `wrap`: the refinement would be assumed of the value
// that the write stores.

use thrust_macros::sig;
use thrust_models::model::{Int, Mut};
use thrust_models::{exists, Ghost, Model};

enum Wrap<T> {
    Of(T),
}

impl<T: Model> Model for Wrap<T> {
    type Ty = Wrap<<T as Model>::Ty>;
}

//~v ERROR: names the final value of a `&mut`
#[sig(fn(
    kept: Ghost<&mut i64>,
    wrap: Wrap<{ p: &mut i64 | *p == 1 || !kept == 1 }>,
    tie: { t: i64 | exists(|p: Mut<Int>| wrap == Wrap::Of(p) && !p == !kept) }
) -> { r: () | true })]
fn write(kept: Ghost<&mut i64>, wrap: Wrap<&mut i64>, tie: i64) {
    let Wrap::Of(p) = wrap;
    *p = 5;
    assert!(*p == 1);
}

fn main() {
    let mut a = 1_i64;
    let borrow = &mut a;
    let kept: Ghost<&mut i64> = ghost!(borrow);
    write(kept, Wrap::Of(borrow), 0);
}
