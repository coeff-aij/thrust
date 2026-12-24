//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `pass` is analyzed at `W<U>`, which names the type parameter of its caller. There `T::Assoc` is
// a `&mut`, so the move of `h.0` leaves nothing for the drop of `h` to resolve.
use std::marker::PhantomData;

trait Tr {
    type Assoc;
}

struct W<'a, U>(PhantomData<(&'a (), U)>);

impl<'a, U> Tr for W<'a, U> {
    type Assoc = &'a mut i64;
}

fn pass<T: Tr>(x: T::Assoc) -> T::Assoc {
    let held = (x, 1);
    held.0
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn caller<U>(_u: &U) {
    let mut n: i64 = 0;
    let q = pass::<W<'_, U>>(&mut n);
    *q = 5;
    assert!(n == 7); // it is 5
}

fn main() {}
