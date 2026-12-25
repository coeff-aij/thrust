//@error-in-other-file: does not have every value of `i64`
//@compile-flags: -C debug-assertions=off
use thrust_macros::{ensures, requires};
use thrust_models::Model;
// The model of `S` is that of a `u64`, so its value is assumed not to be negative, also after
// `inner` lends the `i64` out and `wrong` writes -1 to it. The field is not read through it.
struct S(i64);

impl Model for S {
    type Ty = <u64 as Model>::Ty;
}

#[requires(true)]
#[ensures(*s >= 0)]
fn nonnegative(s: &S) {}

#[requires(true)]
#[ensures(*result == *s && !result == !s)]
fn inner(s: &mut S) -> &mut i64 {
    &mut s.0
}

#[requires(true)]
#[ensures(false)]
fn wrong(s: &mut S) {
    *inner(s) = -1;
    nonnegative(s);
}

fn main() {
    wrong(&mut S(1));
    assert!(false);
}
