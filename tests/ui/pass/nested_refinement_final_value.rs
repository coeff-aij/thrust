//@check-pass
//@compile-flags: -C debug-assertions=off

// A refinement nested in a type names the current value of a `&mut`.

enum Wrap<T> {
    Of(T),
}

impl<T: thrust_models::Model> thrust_models::Model for Wrap<T> {
    type Ty = Wrap<<T as thrust_models::Model>::Ty>;
}

#[thrust_macros::sig(fn(wrap: Wrap<{ p: &mut i64 | *p == 1 }>) -> { r: i64 | r == 1 })]
fn read(wrap: Wrap<&mut i64>) -> i64 {
    let Wrap::Of(p) = wrap;
    *p
}

fn main() {
    let mut a = 1;
    assert!(read(Wrap::Of(&mut a)) == 1);
}
