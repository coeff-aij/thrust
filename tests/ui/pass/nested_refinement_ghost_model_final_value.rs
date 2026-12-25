//@check-pass
//@compile-flags: -C debug-assertions=off

// A refinement nested in a type names the current value of the model of a borrow in a ghost.

use thrust_macros::{ghost, sig};
use thrust_models::model::{Int, Mut};
use thrust_models::{Ghost, Model};

enum Wrap<T> {
    Of(T),
}

impl<T: Model> Model for Wrap<T> {
    type Ty = Wrap<<T as Model>::Ty>;
}

#[sig(fn(kept: Ghost<Mut<Int>>, n: i64, wrap: Wrap<{ p: &mut i64 | *p == *kept && *kept == n }>) -> { r: i64 | r == n })]
fn read(kept: Ghost<Mut<Int>>, n: i64, wrap: Wrap<&mut i64>) -> i64 {
    let Wrap::Of(p) = wrap;
    *p
}

fn main() {
    let mut a = 1_i64;
    let borrow = &mut a;
    let kept = ghost!(|borrow: &mut i64| -> Mut<Int> { borrow });
    read(kept, 1, Wrap::Of(borrow));
}
