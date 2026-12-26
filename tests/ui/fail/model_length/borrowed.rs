//@error-in-other-file: states more of what is behind a `&mut`
//@compile-flags: -C debug-assertions=off
use thrust_models::Model;

// As `built.rs`, with the vector and the array behind a `&mut`. The vector has two elements here, but
// whoever holds the borrow may push to it, and the model states the length of what is there in the end
// too: `model_behind_mut/destructor_length.rs`.
struct Two<'a>(&'a mut [i64; 2]);

struct Items<'a>(&'a mut Vec<i64>);

impl<'a> Model for Items<'a> {
    type Ty = Two<'a>;
}

fn main() {
    let mut vector = vec![1, 2];
    let items = Items(&mut vector);
    assert!(true);
}
