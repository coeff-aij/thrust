//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `post_of_partly_covered_impl` through a second generic function; `S`'s `eq` writes no contract, so its body is
// verified against std.rs's at `(S, S)`.

use thrust_macros::{ensures, logic, post, requires};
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

impl<B: Key> PartialEq<B> for S {
    fn eq(&self, other: &B) -> bool {
        self.a == other.key()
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
