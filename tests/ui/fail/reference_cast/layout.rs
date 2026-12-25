//@compile-flags: -C debug-assertions=off

// Without `repr(transparent)` the layouts may differ.
// `Wrapper` has the model, and no promise of the layout, of `[T]`.
use thrust_models::Model;

struct Wrapper<T> {
    raw: [T],
}

impl<T: Model> Model for Wrapper<T> {
    type Ty = <[T] as Model>::Ty;
}

#[thrust::callable]
fn cast<T>(raw: &[T]) -> &Wrapper<T> {
    unsafe { &*(raw as *const [T] as *const Wrapper<T>) } //~ ERROR: taking a raw pointer is not supported: its model carries no information
}

fn main() {}
