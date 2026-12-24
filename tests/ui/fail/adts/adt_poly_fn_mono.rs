//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, requires};
use thrust_models::Model;
pub enum X<T> {
    A(T),
}

impl<T> Model for X<T> {
    type Ty = Self;
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn rand() -> X<i32> { unimplemented!() }

fn inv(x: X<i32>) -> X<i32> {
    match x {
        X::A(i) => X::A(-i),
    }
}

fn is_pos(x: &X<i32>) -> bool {
    match x {
        X::A(i) => *i > 0,
    }
}

fn pos() -> X<i32> {
    let x = rand();
    if !is_pos(&x) { loop {} }
    x
}

fn main() {
    let x = pos();
    assert!(is_pos(&inv(x)));
}
