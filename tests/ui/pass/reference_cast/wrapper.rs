//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// A reference cast through a raw pointer to a `repr(transparent)` wrapper, or back, is the reborrow.
use std::marker::PhantomData;
use thrust_macros::{ensures, requires};
use thrust_models::Model;

#[repr(transparent)]
struct Wrapper<I, T> {
    _marker: PhantomData<fn(&I)>,
    raw: [T],
}

impl<I, T: Model> Model for Wrapper<I, T> {
    type Ty = <[T] as Model>::Ty;
}

impl<I, T> Wrapper<I, T> {
    #[requires(true)]
    #[ensures(*result == *raw)]
    fn from_raw(raw: &[T]) -> &Self {
        let ptr: *const [T] = raw;
        unsafe { &*(ptr as *const Self) }
    }

    #[requires(true)]
    #[ensures(*result == *raw && !result == !raw)]
    fn from_raw_mut(raw: &mut [T]) -> &mut Self {
        let ptr: *mut [T] = raw;
        unsafe { &mut *(ptr as *mut Self) }
    }

    #[requires(true)]
    #[ensures(*result == *self && !result == !self)]
    fn as_raw_mut(&mut self) -> &mut [T] {
        unsafe { &mut *(self as *mut Self as *mut [T]) }
    }

    #[requires(true)]
    #[ensures(*result == *other)]
    fn from_reassigned<'a>(mut raw: &'a [T], other: &'a [T]) -> &'a Self {
        raw = other;
        unsafe { &*(raw as *const [T] as *const Self) }
    }
}

#[repr(transparent)]
struct Outer<T>(Wrapper<u8, T>);

impl<T: Model> Model for Outer<T> {
    type Ty = <[T] as Model>::Ty;
}

#[requires(true)]
#[ensures(*result == *raw)]
fn wrap_twice<T>(raw: &[T]) -> &Outer<T> {
    unsafe { &*(raw as *const [T] as *const Outer<T>) }
}

#[thrust::callable]
fn write_through_both(a: &mut [i64]) {
    if a.len() == 0 {
        return;
    }
    a[0] = 1;
    Wrapper::<u8, i64>::from_raw_mut(a).as_raw_mut()[0] = 2;
    assert!(a[0] == 2);
    a[0] = 3;
    let raw = &Wrapper::<u8, i64>::from_raw(a).raw;
    assert!(raw[0] == 3);
}

fn main() {}
