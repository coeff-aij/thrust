//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -C opt-level=1
//@rustc-env: THRUST_OPTIMIZED_MIR=1
use thrust_models::Model;
// The field is written through the `deref_copy` of the `Box` behind `b`.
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
