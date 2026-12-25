//@compile-flags: -C debug-assertions=off

// A `&mut` made from a shared reference is undefined, also when the result is shared.
// `Wrapper` has the layout and the model of `i64`.
use thrust_models::Model;

#[repr(transparent)]
struct Wrapper(i64);

impl Model for Wrapper {
    type Ty = <i64 as Model>::Ty;
}

#[thrust::callable]
#[allow(invalid_reference_casting)]
fn cast(n: &i64) -> &Wrapper {
    let wrapper = unsafe { &mut *(n as *const i64 as *mut Wrapper) }; //~ ERROR: taking a raw pointer is not supported: its model carries no information
    wrapper
}

fn main() {}
