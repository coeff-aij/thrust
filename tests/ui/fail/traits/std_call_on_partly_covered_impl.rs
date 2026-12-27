//@error-in-other-file: Unsat
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The spec of `==` on `Option<S>` rests on `S`'s `eq` at `(S, S)`, where the contract of the impl, over every `B`,
// does not refine std.rs's.

use thrust_macros::{ensures, requires};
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

fn main() {
    let x = Some(S { a: 1 });
    let y = Some(S { a: 1 });
    assert!(x == y);
}
