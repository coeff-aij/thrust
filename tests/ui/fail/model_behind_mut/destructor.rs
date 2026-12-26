//@error-in-other-file: states more of what is behind a `&mut`
//@compile-flags: -C debug-assertions=off
use thrust_models::Model;
// As `borrow_ended.rs`, with -1 written by the destructor of the field.
struct Writes<'a>(&'a mut i64);

impl<'a> Drop for Writes<'a> {
    fn drop(&mut self) {
        *self.0 = -1;
    }
}

struct Natural<'a>(&'a mut u64);

struct S<'a>(Writes<'a>);

impl<'a> Model for S<'a> {
    type Ty = Natural<'a>;
}

fn main() {
    let mut x = 1i64;
    {
        let s = S(Writes(&mut x));
    }
    assert!(x >= 0);
}
