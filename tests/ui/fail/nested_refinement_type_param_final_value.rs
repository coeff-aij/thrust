//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `T` stands for a `&mut`, whose final value its contract reads: `kept` may be the ghost of the
// borrow in `wrap`.

use thrust_macros::{context, logic, sig};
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
//~v ERROR: names the final value of a `&mut`
#[sig(fn(
    kept: Ghost<T>,
    wrap: Wrap<{ p: &mut i64 | *p == 1 || T::last(kept) == 1 }>,
    tie: { t: i64 | exists(|p: Mut<Int>| wrap == Wrap::Of(p) && !p == T::last(kept)) }
) -> { r: () | true })]
fn write<T: Last>(kept: Ghost<T>, wrap: Wrap<&mut i64>, tie: i64) {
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
