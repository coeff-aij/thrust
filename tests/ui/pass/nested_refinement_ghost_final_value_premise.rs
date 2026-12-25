//@check-pass
//@compile-flags: -C debug-assertions=off

// `requires` states of the whole parameter what a refinement nested in its type may not: the final
// value of the borrow, by its ghost.

use thrust_macros::{ensures, requires};
use thrust_models::model::{Int, Mut};
use thrust_models::{exists, Ghost, Model};

enum Wrap<T> {
    Of(T),
}

impl<T: Model> Model for Wrap<T> {
    type Ty = Wrap<<T as Model>::Ty>;
}

#[requires(exists(|p: Mut<Int>| wrap == Wrap::Of(p) && (!kept == 5 ==> *p == 1) && !p == !kept))]
#[ensures(!kept == 5)]
fn write(kept: Ghost<&mut i64>, wrap: Wrap<&mut i64>) {
    let Wrap::Of(p) = wrap;
    *p = 5;
}

fn main() {
    let mut a = 1_i64;
    let borrow = &mut a;
    let kept: Ghost<&mut i64> = ghost!(borrow);
    write(kept, Wrap::Of(borrow));
}
