//@compile-flags: -C debug-assertions=off

// The lifetimes of a closure's signature are not compared.
use thrust_models::Model;

#[repr(transparent)]
struct Wrapper<T> {
    raw: [T],
}

impl<T: Model> Model for Wrapper<T> {
    type Ty = <[T] as Model>::Ty;
}

#[thrust::callable]
fn cast<'a>(raw: &'a [i64]) -> &'a Wrapper<i64> {
    let cast = |raw: &'a [i64]| -> &'a Wrapper<i64> {
        unsafe { &*(raw as *const [i64] as *const Wrapper<i64>) } //~ ERROR: taking a raw pointer is not supported: its model carries no information
    };
    cast(raw)
}

fn main() {}
