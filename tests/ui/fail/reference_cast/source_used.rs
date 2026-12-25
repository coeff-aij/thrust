//@compile-flags: -C debug-assertions=off

// The source is written while the result lives.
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
fn cast(raw: &mut [i64]) -> &mut Wrapper<i64> {
    let ptr: *mut [i64] = raw; //~ ERROR: taking a raw pointer is not supported: its model carries no information
    let result = unsafe { &mut *(ptr as *mut Wrapper<i64>) };
    if raw.len() > 0 {
        raw[0] = 1;
    }
    result
}

fn main() {}
