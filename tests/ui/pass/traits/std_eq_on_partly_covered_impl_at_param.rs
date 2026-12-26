//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `same` at `Option<S>` runs std's `eq`, whose spec rests on `S`'s `eq` at `(S, S)`, where the contract of the
// impl, over every `B`, refines std.rs's.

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

#[thrust_macros::context]
impl<B: Key> PartialEq<B> for S {
    #[requires(true)]
    #[ensures(result == ((*self).0 == B::id(*other)))]
    fn eq(&self, other: &B) -> bool {
        self.a == other.key()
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
