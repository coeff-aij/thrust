//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_PER_INSTANCE_GENERICS=1

// The referents are the same type at the instance analyzed only because lifetimes are erased there.
use thrust_models::Model;

#[repr(transparent)]
struct Wrapper<T> {
    raw: [T],
}

impl<T: Model> Model for Wrapper<T> {
    type Ty = <[T] as Model>::Ty;
}

#[thrust::callable]
fn cast<T, U>(raw: &[T]) -> &Wrapper<U> {
    unsafe { &*(raw as *const [T] as *const Wrapper<U>) } //~ ERROR: taking a raw pointer is not supported: its model carries no information
}

#[thrust::callable]
fn extend<'a>(raw: &'a [&'a i64]) -> &'a Wrapper<&'static i64> {
    cast::<&'a i64, &'static i64>(raw)
}

fn main() {}
