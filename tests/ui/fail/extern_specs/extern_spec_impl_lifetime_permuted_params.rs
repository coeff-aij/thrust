//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A free-function extern spec that declares the type parameters of the method it specifies in
// another order (`<U, T>` against the method's `[T, 'c, U]`): the caller takes the result for the
// boxed value, of the other parameter `T`, which the contract does not give.
use thrust_macros::{ensures, requires};
use thrust_models::Model;

trait Pick {
    fn pick<'c, U: Model>(&'c self, u: U, x: i32) -> U
    where
        'c: 'c;
}

impl<T: Model> Pick for Box<T> {
    fn pick<'c, U: Model>(&'c self, u: U, _x: i32) -> U
    where
        'c: 'c,
    {
        u
    }
}

#[thrust::extern_spec_fn]
#[requires(x > 0)]
#[ensures(result == u)]
fn _extern_spec_pick<'c, U: Model, T: Model>(b: &'c Box<T>, u: U, x: i32) -> U {
    <Box<T> as Pick>::pick::<U>(b, u, x)
}

fn main() {
    let b = Box::new(5u32);
    let y = b.pick(true, 3);
    assert!(y);
    let n = Box::new(5i32);
    let z = n.pick(7i32, 3);
    assert!(z == 5);
}
