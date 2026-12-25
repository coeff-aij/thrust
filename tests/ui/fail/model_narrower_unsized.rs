//@error-in-other-file: states what that of the second does not
//@compile-flags: -C debug-assertions=off
use thrust_models::{model, Model};
// As `model_narrower_than_field.rs`, with the struct unsized to one that has the model of the field:
// `n` is assumed not to be negative, and -1 is written to it.
struct S<'a, T: ?Sized>(&'a mut i64, T);

impl<'a> Model for S<'a, [i64; 1]> {
    type Ty = (model::Mut<<u64 as Model>::Ty>, <[i64; 1] as Model>::Ty);
}

impl<'a> Model for S<'a, [i64]> {
    type Ty = (model::Mut<<i64 as Model>::Ty>, <[i64] as Model>::Ty);
}

fn main() {
    let mut n = 1;
    let array: Box<S<'_, [i64; 1]>> = Box::new(S(&mut n, [1]));
    let slice: Box<S<'_, [i64]>> = array;
    *slice.0 = -1;
    assert!(n >= 0);
}
