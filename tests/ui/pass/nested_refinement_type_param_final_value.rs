//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `requires` states of the whole parameter what a refinement nested in its type may not: a value of
// a type parameter, which may be the ghost of the borrow.

use thrust_macros::{context, ensures, logic, requires};
use thrust_models::model::{Int, Mut};
use thrust_models::{exists, Ghost, Model};

enum Wrap<T> {
    Of(T),
}

impl<T: Model> Model for Wrap<T> {
    type Ty = Wrap<<T as Model>::Ty>;
}

trait Last: Model {
    #[logic]
    fn last(self) -> Int;
}

impl Last for &mut i64 {
    #[logic]
    fn last(self) -> Int {
        !self
    }
}

#[context]
#[requires(exists(|p: Mut<Int>| wrap == Wrap::Of(p) && !p == T::last(kept)))]
#[ensures(T::last(kept) == 5)]
fn write<T: Last>(kept: Ghost<T>, wrap: Wrap<&mut i64>) {
    let Wrap::Of(p) = wrap;
    *p = 5;
}

fn main() {
    let mut a = 1_i64;
    let borrow = &mut a;
    let kept: Ghost<&mut i64> = ghost!(borrow);
    write(kept, Wrap::Of(borrow));
}
