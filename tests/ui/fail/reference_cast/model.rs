//@compile-flags: -C debug-assertions=off

// `Number` has an integer as its model, but not that of the `i64` in it: the field between them has
// a `bool`.
use thrust_models::Model;

#[repr(transparent)]
struct Flag(i64);

impl Model for Flag {
    type Ty = <bool as Model>::Ty;
}

#[repr(transparent)]
struct Number(Flag);

impl Model for Number {
    type Ty = <i64 as Model>::Ty;
}

#[thrust::callable]
fn cast(n: &i64) -> &Number {
    unsafe { &*(n as *const i64 as *const Number) } //~ ERROR: taking a raw pointer is not supported: its model carries no information
}

fn main() {}
