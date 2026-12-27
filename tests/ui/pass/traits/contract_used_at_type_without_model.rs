//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A trusted function runs functions with a written contract at types that have no `Model` and at
// functions of which Thrust has no contract. The analysis over the type parameters proves the
// contract there too, and the type of the function at the arguments is not needed for it.

use std::mem::MaybeUninit;

use thrust_macros::{ensures, pre, requires};

#[thrust::callable]
fn keep<T>(t: T) -> T {
    t
}

struct Guard<T>(T);

impl<T> Drop for Guard<T> {
    fn drop(&mut self) {}
}

struct Node {
    next: Option<Box<Node>>,
}

struct Id(i64);

#[requires(pre!(f(1)))]
#[ensures(true)]
fn apply<R, F: Fn(i64) -> R>(f: F) {
    f(1);
}

#[requires(pre!(f(1)))]
#[ensures(true)]
fn apply_mut<R, F: FnMut(i64) -> R>(mut f: F) {
    f(1);
}

#[thrust::trusted]
#[requires(true)]
#[ensures(true)]
fn start() {
    let _ = keep(1.5f64);
    let _ = keep(MaybeUninit::<i64>::uninit());
    let _ = keep(Node { next: None });
    let _guard = Guard(1.5f64);

    apply(i64::wrapping_neg);
    apply(Id);
    apply(i64::wrapping_neg as fn(i64) -> i64);
    apply(&i64::wrapping_neg as &dyn Fn(i64) -> i64);

    apply_mut(i64::wrapping_neg);
    apply_mut(Id);
    apply_mut(i64::wrapping_neg as fn(i64) -> i64);
    apply_mut(&i64::wrapping_neg as &dyn Fn(i64) -> i64);
}

fn main() {
    start();
}
