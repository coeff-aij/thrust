//@error-in-other-file: states what that of the second does not
//@compile-flags: -C debug-assertions=off
use thrust_models::Model;
// As `model_narrower_than_field.rs`, with the struct unsized to one that has the model of the field:
// the field is assumed not to be negative, and -1 is written to it.
struct S<T: ?Sized>(i64, T);

impl Model for S<[i64; 1]> {
    type Ty = (<u64 as Model>::Ty, <[i64; 1] as Model>::Ty);
}

impl Model for S<[i64]> {
    type Ty = (<i64 as Model>::Ty, <[i64] as Model>::Ty);
}

fn lower(array: &mut S<[i64; 1]>) {
    let slice: &mut S<[i64]> = array;
    slice.0 = -1;
}

fn main() {
    let mut array = S(1, [1]);
    lower(&mut array);
    assert!(false);
}
