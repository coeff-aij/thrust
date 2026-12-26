//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `same` at `Option<S>` runs std's `eq`, whose spec rests on `S`'s `eq` at `(S, S)`, where the contract of the
// impl, over every `B`, does not refine std.rs's.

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
    let x = Some(S { a: 1 });
    assert!(same(&x, &x));
}
