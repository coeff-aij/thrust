//@compile-flags: -C debug-assertions=off

// `Never` has the layout and the model of `i64`, and no value: its other field is of an empty type,
// from which a caller of `cast` could conclude anything.
use thrust_models::Model;

#[repr(transparent)]
struct Never {
    n: i64,
    never: std::convert::Infallible,
}

impl Model for Never {
    type Ty = <i64 as Model>::Ty;
}

#[thrust::callable]
fn cast(n: &i64) -> &Never {
    unsafe { &*(n as *const i64 as *const Never) } //~ ERROR: taking a raw pointer is not supported: its model carries no information
}

fn main() {}
