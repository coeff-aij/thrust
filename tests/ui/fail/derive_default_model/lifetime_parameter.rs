//@compile-flags: -C debug-assertions=off

// A lifetime is no argument that the forms could depend on, so the derive is an error itself.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Number(i64);

impl Model for Number {
    type Ty = <i64 as Model>::Ty;
}

impl Default for Number {
    #[thrust::callable]
    fn default() -> Self {
        Number(-1)
    }
}

#[derive(Default)] //~ ERROR: has another form than the fields
struct V<'a>(Number, bool, PhantomData<&'a u8>);

impl<'a> Model for V<'a> {
    type Ty = <u64 as Model>::Ty;
}

#[thrust::trusted]
#[requires(true)]
#[ensures(result == *v)]
fn number(v: &V<'_>) -> i64 {
    (v.0).0
}

fn main() {
    let v = V::default();
    assert!(number(&v) >= 0);
}
