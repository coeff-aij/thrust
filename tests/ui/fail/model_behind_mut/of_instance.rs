//@error-in-other-file: states more of what is behind a `&mut`
//@compile-flags: -C debug-assertions=off
use thrust_models::Model;
// As `borrow_ended.rs`, with the struct built by a generic function and a model at an instance.
struct S<T>(T);

impl<'a, 'b> Model for S<&'a mut &'b mut i64> {
    type Ty = (&'a mut &'b mut u64,);
}

fn make<T>(value: T) -> S<T> {
    S(value)
}

fn main() {
    let mut x = 1i64;
    let mut p = &mut x;
    {
        let s = make(&mut p);
    }
    *p = -1;
    assert!(x >= 0);
}
