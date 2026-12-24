//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `consume` is analyzed at `W<U>`, which names the type parameter of its caller. There `T::Assoc`
// is a type with a destructor, which the end of `consume` runs.
use std::marker::PhantomData;

trait Tr {
    type Assoc;
}

struct SetOnDrop<'a>(&'a mut i64);

impl<'a> Drop for SetOnDrop<'a> {
    fn drop(&mut self) {
        *self.0 = 7;
    }
}

struct W<'a, U>(PhantomData<(&'a (), U)>);

impl<'a, U> Tr for W<'a, U> {
    type Assoc = SetOnDrop<'a>;
}

fn consume<T: Tr>(x: T::Assoc) {
    let _x = x;
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn caller<U>(_u: &U) {
    let mut n: i64 = 0;
    consume::<W<'_, U>>(SetOnDrop(&mut n));
    assert!(n == 0); // it is 7
}

fn main() {}
