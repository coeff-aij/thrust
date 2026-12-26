//@check-pass
//@compile-flags: -A unused -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The spec of `==` on `Option` rests on the `eq` of `Ad<U>`, an impl whose parameter `A` only the associated
// type of `C` fixes. Its contract, over every `B`, gives std.rs's.

use thrust_macros::{ensures, logic, requires};
use thrust_models::{model::Int, Model};

trait Out {
    type O;
}

struct U;

impl Model for U {
    type Ty = U;
}

impl Out for U {
    type O = i64;
}

struct Ad<C> {
    n: i64,
    c: C,
}

impl<C: Model> Model for Ad<C> {
    type Ty = (Int, C::Ty);
}

trait Key: Model {
    #[logic]
    fn id(self) -> Int;

    #[requires(true)]
    #[ensures(result == Self::id(*self))]
    fn key(&self) -> i64;
}

impl<C: Model> Key for Ad<C> {
    #[logic]
    fn id(self) -> Int {
        self.0
    }

    fn key(&self) -> i64 {
        self.n
    }
}

#[thrust_macros::context]
impl<C: Out<O = A> + Model, A: Model, B: Key> PartialEq<B> for Ad<C> {
    #[requires(true)]
    #[ensures(result == ((*self).0 == B::id(*other)))]
    fn eq(&self, other: &B) -> bool {
        self.n == other.key()
    }
}

fn main() {
    let x = Some(Ad { n: 1, c: U });
    let y = Some(Ad { n: 1, c: U });
    assert!(x == y);
}
