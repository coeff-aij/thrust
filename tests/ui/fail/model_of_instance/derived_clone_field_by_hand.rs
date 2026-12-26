//@error-in-other-file: field 0 of a value is read, but the value's `Model` is
//@compile-flags: -C debug-assertions=off

// The `Clone` of `Shared<Local>` is not the derived one: it keeps the elements, as its contract states,
// and not the capacity, which is the model of a `Buffer<i64>`.

use std::marker::PhantomData;

use thrust_macros::{ensures, requires};
use thrust_models::Model;

struct Local;

impl Model for Local {
    type Ty = ();
}

#[derive(Clone)]
struct Shared<T>(&'static Vec<i64>, PhantomData<T>);

impl<T> Model for Shared<T> {
    type Ty = <&'static Vec<i64> as Model>::Ty;
}

impl Clone for Shared<Local> {
    #[thrust::trusted]
    #[requires(true)]
    #[ensures(result == *self)]
    fn clone(&self) -> Self {
        Shared(Box::leak(Box::new(self.0.to_vec())), PhantomData)
    }
}

#[derive(Clone)]
struct Buffer<X>(Shared<Local>, X);

impl Model for Buffer<i64> {
    type Ty = thrust_models::model::Int;
}

#[thrust::trusted]
#[requires(true)]
#[ensures(result == *buffer)]
fn capacity(buffer: &Buffer<i64>) -> usize {
    (buffer.0).0.capacity()
}

#[thrust::trusted]
#[requires(true)]
#[ensures(result >= 10)]
fn buffer() -> Buffer<i64> {
    let shared = Box::leak(Box::new(Vec::with_capacity(10)));
    Buffer(Shared(shared, PhantomData), 0)
}

fn main() {
    let buffer = buffer();
    let copy = buffer.clone();
    assert!(capacity(&copy) >= 10);
}
