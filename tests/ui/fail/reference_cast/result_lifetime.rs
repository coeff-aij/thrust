//@compile-flags: -C debug-assertions=off

// The result would outlive the borrow of its source, which the raw pointer hides from rustc.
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
fn cast<T>(raw: &[T]) -> &'static Wrapper<T> {
    unsafe { &*(raw as *const [T] as *const Wrapper<T>) } //~ ERROR: taking a raw pointer is not supported: its model carries no information
}

fn main() {}
