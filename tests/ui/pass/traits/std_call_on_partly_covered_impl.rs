//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The spec of `==` on `Option<S>` rests on `S`'s `eq` at `(S, S)`, where the contract of the impl, over every `B`,
// refines std.rs's.

use thrust_macros::{ensures, logic, requires};
use thrust_models::{model::Int, Model};

struct S {
    a: i64,
}

impl Model for S {
    type Ty = (Int,);
}

trait Key: Model {
    #[logic]
    fn id(self) -> Int;

    #[requires(true)]
    #[ensures(result == Self::id(*self))]
    fn key(&self) -> i64;
}

impl Key for S {
    #[logic]
    fn id(self) -> Int {
        self.0
    }

    fn key(&self) -> i64 {
        self.a
    }
}

#[thrust_macros::context]
impl<B: Key> PartialEq<B> for S {
    #[requires(true)]
    #[ensures(result == ((*self).0 == B::id(*other)))]
    fn eq(&self, other: &B) -> bool {
        self.a == other.key()
    }
}

fn main() {
    let x = Some(S { a: 1 });
    let y = Some(S { a: 1 });
    assert!(x == y);
}
