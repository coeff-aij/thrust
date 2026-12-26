//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// `wrap` is stored in a place that an older `&mut` borrows, the one whose ghost its refinement
// names: the place keeps the refinement of that `&mut`, which says nothing of its final value.

use thrust_macros::sig;
use thrust_models::model::Int;
use thrust_models::{exists, Ghost, Model};

enum Wrap<T> {
    Of(T),
}

impl<T: Model> Model for Wrap<T> {
    type Ty = Wrap<<T as Model>::Ty>;
}

#[sig(fn(
    kept: Ghost<&mut Wrap<i64>>,
    wrap: Wrap<{ v: i64 | v == 1 || exists(|end: Int| !kept == Wrap::Of(end) && end == 1) }>,
    tied: { t: (&mut Wrap<i64>,) | !t.0 == !kept }
) -> { r: () | true })]
fn store(kept: Ghost<&mut Wrap<i64>>, wrap: Wrap<i64>, tied: (&mut Wrap<i64>,)) {
    let place = tied.0;
    *place = wrap;
    let Wrap::Of(v) = &mut *place;
    *v = 5;
    assert!(*v == 1);
}

fn main() {
    let mut a = Wrap::Of(1_i64);
    let borrow: &mut Wrap<i64> = &mut a;
    let kept: Ghost<&mut Wrap<i64>> = ghost!(borrow);
    store(kept, Wrap::Of(1), (borrow,));
}
