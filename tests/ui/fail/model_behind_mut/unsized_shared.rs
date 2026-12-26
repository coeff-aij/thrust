//@error-in-other-file: states more of what is behind a `&mut`
//@compile-flags: -C debug-assertions=off
use thrust_models::Model;
// As `borrow_ended.rs`, with the range stated by the model of the struct that it is unsized to.
struct S<'a, 'b, T: ?Sized>(&'a &'b mut i64, T);

impl<'a, 'b> Model for S<'a, 'b, [i64; 1]> {
    type Ty = (&'a &'b mut i64, [i64; 1]);
}

impl<'a, 'b> Model for S<'a, 'b, [i64]> {
    type Ty = (&'a &'b mut u64, <[i64] as Model>::Ty);
}

fn main() {
    let mut x = 1i64;
    let p = &mut x;
    {
        let array = S(&p, [1]);
        let slice: &S<'_, '_, [i64]> = &array;
    }
    *p = -1;
    assert!(false);
}
