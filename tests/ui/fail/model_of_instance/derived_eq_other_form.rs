//@error-in-other-file: field 0 of a value is read, but the value's `Model` is
//@compile-flags: -C debug-assertions=off

// The derived `==` compares the fields, which says nothing of whether the two models are equal: here
// the sequence does not say where the ring starts.

use thrust_models::Model;

#[derive(PartialEq)]
struct Ring<X>(X, usize);

impl Model for Ring<i64> {
    type Ty = <Vec<i64> as Model>::Ty;
}

#[thrust::callable]
fn same(x: &Ring<i64>, y: &Ring<i64>) -> bool {
    *x == *y
}

fn main() {}
