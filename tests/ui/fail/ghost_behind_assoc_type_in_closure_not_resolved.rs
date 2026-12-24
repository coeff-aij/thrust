//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `consume` is analyzed at `W<U>`, which names the type parameter of its caller. There
// `T::Assoc` is a ghost, captured by a closure whose end does not resolve it.
use std::marker::PhantomData;

use thrust_macros::ghost;
use thrust_models::Ghost;

trait Tr {
    type Assoc;
}

struct W<'a, U>(PhantomData<(&'a (), U)>);

impl<'a, U> Tr for W<'a, U> {
    type Assoc = Ghost<&'a mut i64>;
}

fn consume<T: Tr>(x: T::Assoc) {
    let read = move || {
        let _x = &x;
    };
    read();
}

#[thrust_macros::requires(true)]
#[thrust_macros::ensures(true)]
fn caller<U>(_u: &U) {
    let mut n: i64 = 0;
    let p = &mut n;
    let g: Ghost<&mut i64> = ghost!(|p: &mut i64| -> &mut i64 { p });
    *p = 5;
    consume::<W<'_, U>>(g);
    assert!(n == 7); // it is 5
}

fn main() {}
