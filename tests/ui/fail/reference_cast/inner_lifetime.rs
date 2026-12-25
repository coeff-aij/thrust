//@compile-flags: -C debug-assertions=off

// The cast changes a lifetime inside the referent.
// `Wrapper` has the layout and the model of `[T]`.
use thrust_models::Model;

#[repr(transparent)]
struct Wrapper<T> {
    raw: [T],
}

impl<T: Model> Model for Wrapper<T> {
    type Ty = <[T] as Model>::Ty;
}

#[thrust::callable]
fn cast<'a, 'b>(raw: &'a [&'b i64]) -> &'a Wrapper<&'static i64> {
    unsafe { &*(raw as *const [&'b i64] as *const Wrapper<&'static i64>) } //~ ERROR: taking a raw pointer is not supported: its model carries no information
}

fn main() {}
