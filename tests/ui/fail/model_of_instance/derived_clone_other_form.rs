//@error-in-other-file: field 0 of a value is read, but the value's `Model` is
//@compile-flags: -C debug-assertions=off

// The model is the capacity, which the model of a `Vec` leaves out and its clone does not keep. The
// trusted contracts hold.

use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[derive(Clone)]
struct Buffer<X>(Vec<X>, usize);

impl Model for Buffer<i64> {
    type Ty = <usize as Model>::Ty;
}

#[thrust::trusted]
#[requires(true)]
#[ensures(result == *buffer)]
fn capacity(buffer: &Buffer<i64>) -> usize {
    buffer.0.capacity()
}

#[thrust::trusted]
#[requires(true)]
#[ensures(result >= 10)]
fn buffer() -> Buffer<i64> {
    Buffer(Vec::with_capacity(10), 0)
}

fn main() {
    let copy = buffer().clone();
    assert!(capacity(&copy) >= 10);
}
