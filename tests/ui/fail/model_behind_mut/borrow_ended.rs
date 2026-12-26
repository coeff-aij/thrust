//@error-in-other-file: states more of what is behind a `&mut`
//@compile-flags: -C debug-assertions=off
use thrust_models::Model;
// The model states that what is behind the inner `&mut` is a `u64`. That is assumed of the value it
// has in the end too, and -1 is written there once the outer borrow has ended.
struct S<'a, 'b>(&'a mut &'b mut i64);

impl<'a, 'b> Model for S<'a, 'b> {
    type Ty = (&'a mut &'b mut u64,);
}

fn main() {
    let mut x = 1i64;
    let mut p = &mut x;
    {
        let s = S(&mut p);
    }
    *p = -1;
    assert!(false);
}
