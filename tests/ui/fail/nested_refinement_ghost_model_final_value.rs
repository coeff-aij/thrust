//@compile-flags: -C debug-assertions=off

// The model of a borrow in a ghost has the final value of the borrow as well.

use thrust_macros::{ghost, sig};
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
    kept: Ghost<Mut<Int>>,
    n: i64,
    wrap: Wrap<{ p: &mut i64 | *p == 1 || !kept == n }>,
    tie: { t: i64 | exists(|p: Mut<Int>| wrap == Wrap::Of(p) && !p == !kept && n == 1) }
) -> { r: () | true })]
fn write(kept: Ghost<Mut<Int>>, n: i64, wrap: Wrap<&mut i64>, tie: i64) {
    let Wrap::Of(p) = wrap;
    *p = 5;
    assert!(*p == 1);
}

fn main() {
    let mut a = 1_i64;
    let borrow = &mut a;
    let kept = ghost!(|borrow: &mut i64| -> Mut<Int> { borrow });
    write(kept, 1, Wrap::Of(borrow), 0);
}
