//@compile-flags: -C debug-assertions=off

// The refinement would be assumed of the value that the write stores.

enum Wrap<T> {
    Of(T),
}

impl<T: thrust_models::Model> thrust_models::Model for Wrap<T> {
    type Ty = Wrap<<T as thrust_models::Model>::Ty>;
}

//~v ERROR: names the final value of a `&mut`
#[thrust_macros::sig(fn(wrap: Wrap<{ p: &mut i64 | *p == 1 || !p == 1 }>) -> { r: () | true })]
fn write(wrap: Wrap<&mut i64>) {
    let Wrap::Of(p) = wrap;
    *p = 5;
    assert!(*p == 1);
}

fn main() {
    let mut a = 1;
    write(Wrap::Of(&mut a));
}
