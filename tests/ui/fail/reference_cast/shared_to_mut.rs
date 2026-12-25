//@compile-flags: -C debug-assertions=off

// Writing through a pointer made from a shared reference is undefined.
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
#[allow(invalid_reference_casting)]
fn cast<T>(raw: &[T]) -> &mut Wrapper<T> {
    let ptr: *const [T] = raw; //~ ERROR: taking a raw pointer is not supported: its model carries no information
    unsafe { &mut *(ptr as *mut Wrapper<T>) }
}

fn main() {}
