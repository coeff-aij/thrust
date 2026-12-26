//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off

// The field is written through the borrow of the `Box`, not in a copy of the box.

use thrust_models::Model;

struct Tri {
    a: u32,
}

impl Model for Tri {
    type Ty = Self;
}

fn set(b: &mut Box<Tri>) {
    b.a = 5;
}

fn main() {
    let mut b = Box::new(Tri { a: 1 });
    set(&mut b);
    assert!(b.a == 1);
}
