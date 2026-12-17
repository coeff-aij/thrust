//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The caller of a free-function extern spec of a method whose generics put an early-bound
// lifetime between two type parameters violates the spec's precondition.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

trait Get {
    fn get<'c, U: Model>(&'c self, u: U, x: i32) -> i32
    where
        'c: 'c;
}

impl<T: Model> Get for Box<T> {
    fn get<'c, U: Model>(&'c self, _u: U, x: i32) -> i32
    where
        'c: 'c,
    {
        x
    }
}

#[thrust::extern_spec_fn]
#[requires(x > 0)]
#[ensures(result == x)]
fn _extern_spec_get<'c, T: Model, U: Model>(b: &'c Box<T>, u: U, x: i32) -> i32 {
    <Box<T> as Get>::get::<U>(b, u, x)
}

fn main() {
    let b = Box::new(1u32);
    let y = b.get(true, 0);
    assert!(y == 0);
}
