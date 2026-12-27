//@error-in-other-file: states more of what is behind a `&mut`
//@compile-flags: -C debug-assertions=off
use thrust_models::Model;
// As `borrow_ended.rs`, with the range in the elements of a vector behind the `&mut`.
struct S<'a, 'b>(&'a mut &'b mut Vec<i64>);

impl<'a, 'b> Model for S<'a, 'b> {
    type Ty = (&'a mut &'b mut Vec<u64>,);
}

fn main() {
    let mut vector = vec![1i64];
    let mut p = &mut vector;
    {
        let s = S(&mut p);
    }
    p.push(-1);
    assert!(false);
}
