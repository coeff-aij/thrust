//@error-in-other-file: does not have every value of `&mut i64`
//@compile-flags: -C debug-assertions=off
use thrust_macros::{ensures, requires};
use thrust_models::{model, Model};
// As `model_narrower_than_field.rs`, with the field a component of a tuple and behind a `&mut`,
// whose final value the model says is not negative.
struct S<'a> {
    n: &'a mut i64,
    m: i64,
}

impl Model for S<'_> {
    type Ty = (model::Mut<<u64 as Model>::Ty>, <i64 as Model>::Ty);
}

#[requires(true)]
#[ensures(!(*s).0 >= 0)]
fn nonnegative(s: &S) {}

#[requires(true)]
#[ensures(*result == *s.0 && !result == !s.0)]
fn into_inner<'a>(s: S<'a>) -> &'a mut i64 {
    s.n
}

fn main() {
    let mut x = 1;
    let s = S { n: &mut x, m: 0 };
    nonnegative(&s);
    *into_inner(s) = -1;
    assert!(false);
}
