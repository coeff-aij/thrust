//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// std.rs's contract of `eq` covers `T: PartialEq<U>` only where `U` is `T`, so `same` is verified with an
// unknown `post!`, which at `(S, S)` reads that contract. The contract of `S`'s `eq`, over every `B`,
// does not refine it there.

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

#[thrust_macros::context]
impl<B: Key> PartialEq<B> for S {
    #[requires(true)]
    #[ensures(true)]
    fn eq(&self, other: &B) -> bool {
        false
    }
}

#[requires(true)]
#[ensures(post!(<T as PartialEq<U>>::eq(x, y), result))]
fn same<T: PartialEq<U> + Model, U: Model>(x: &T, y: &U) -> bool {
    *x == *y
}

fn main() {
    let s = S { a: 1 };
    assert!(same(&s, &s));
}
