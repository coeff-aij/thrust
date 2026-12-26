//@check-pass
//@compile-flags: -C debug-assertions=off

// A refinement nested in a type names the current value of a borrow kept in an earlier parameter.

use thrust_macros::sig;
use thrust_models::{Ghost, Model};

enum Wrap<T> {
    Of(T),
}

impl<T: Model> Model for Wrap<T> {
    type Ty = Wrap<<T as Model>::Ty>;
}

#[sig(fn(kept: Ghost<&mut i64>, wrap: Wrap<{ p: &mut i64 | *p == *kept && *kept == 1 }>) -> { r: i64 | r == 1 })]
fn read(kept: Ghost<&mut i64>, wrap: Wrap<&mut i64>) -> i64 {
    let Wrap::Of(p) = wrap;
    *p
}

fn main() {
    let mut a = 1_i64;
    let borrow = &mut a;
    let kept: Ghost<&mut i64> = ghost!(borrow);
    read(kept, Wrap::Of(borrow));
}
