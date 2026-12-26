//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// At the function item `<S as PartialEq<S>>::eq` the `post!` of `apply` is std.rs's contract of `eq`, which the
// contract of `S`'s `eq`, over every `B`, refines there.

use thrust_macros::{ensures, logic, post, pre, requires};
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

#[requires(pre!(f(x, y)))]
#[ensures(post!(f(x, y), result))]
fn apply<F: Fn(&S, &S) -> bool>(f: F, x: &S, y: &S) -> bool {
    f(x, y)
}

fn main() {
    let s = S { a: 1 };
    assert!(apply(<S as PartialEq<S>>::eq, &s, &s));
}
