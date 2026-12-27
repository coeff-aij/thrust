//@error-in-other-file: states more of what is behind a `&mut`
//@compile-flags: -C debug-assertions=off
use thrust_models::Model;
// As `destructor.rs`, with the length of an array that the model states of a vector.
struct Pushes<'a>(&'a mut Vec<i64>);

impl<'a> Drop for Pushes<'a> {
    fn drop(&mut self) {
        self.0.push(3);
    }
}

struct Two<'a>(&'a mut [i64; 2]);

struct S<'a>(Pushes<'a>);

impl<'a> Model for S<'a> {
    type Ty = Two<'a>;
}

fn main() {
    let mut vector = vec![1, 2];
    {
        let s = S(Pushes(&mut vector));
    }
    assert!(vector.len() == 2);
}
