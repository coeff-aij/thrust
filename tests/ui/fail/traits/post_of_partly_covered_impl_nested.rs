//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `post_of_partly_covered_impl` through a second generic function; `S`'s `eq` writes no contract, and its body
// does not meet std.rs's at `(S, S)`.

use thrust_macros::{ensures, post, requires};
use thrust_models::Model;

struct S {
    a: i64,
}

impl Model for S {
    type Ty = S;
}

trait Key: Model {}

impl Key for S {}

impl<B: Key> PartialEq<B> for S {
    fn eq(&self, other: &B) -> bool {
        false
    }
}

#[requires(true)]
#[ensures(post!(<T as PartialEq<U>>::eq(x, y), result))]
fn same<T: PartialEq<U> + Model, U: Model>(x: &T, y: &U) -> bool {
    *x == *y
}

#[requires(true)]
#[ensures(post!(<T as PartialEq<U>>::eq(x, y), result))]
fn same_again<T: PartialEq<U> + Model, U: Model>(x: &T, y: &U) -> bool {
    same(x, y)
}

fn main() {
    let s = S { a: 1 };
    assert!(same_again(&s, &s));
}
