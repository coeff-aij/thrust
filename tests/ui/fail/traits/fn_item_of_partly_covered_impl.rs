//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// At the function item `<S as PartialEq<S>>::eq` the `post!` of `apply` is std.rs's contract of `eq`, which the
// contract of `S`'s `eq`, over every `B`, does not refine there.

use thrust_macros::{ensures, post, pre, requires};
use thrust_models::Model;

struct S {
    a: i64,
}

impl Model for S {
    type Ty = S;
}

trait Key: Model {}

impl Key for S {}

#[thrust_macros::context]
impl<B: Key> PartialEq<B> for S {
    #[requires(true)]
    #[ensures(true)]
    fn eq(&self, other: &B) -> bool {
        false
    }
}

#[requires(pre!(f(x, y)))]
#[ensures(post!(f(x, y), result))]
fn apply<F: Fn(&S, &S) -> bool>(f: F, x: &S, y: &S) -> bool {
    f(x, y)
}

fn main() {
    let s = S { a: 1 };
    assert!(apply(<S as PartialEq<S>>::eq, &s, &s));
}
