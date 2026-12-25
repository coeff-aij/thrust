//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `take` has no contract, so a call at a type parameter is known by its `post!` only. Its argument
// and result are values of the associated type, which `fixed` fixes by a clause and `open` leaves
// open. `fixed` passes on another argument than its contract says.

use thrust_macros::{context, ensures, post, requires};
use thrust_models::Model;

trait P: Model {
    type Y: Model;
    fn take(&self, y: Self::Y) -> Self::Y;
}

struct B<T>(T);
impl<T: Model> Model for B<T> {
    type Ty = B<T::Ty>;
}

#[context]
impl<T: P> B<T> {
    #[requires(true)]
    #[ensures(post!(T::take(a, y), result))]
    fn open(a: &T, y: T::Y) -> T::Y {
        a.take(y)
    }

    #[requires(true)]
    #[ensures(post!(T::take(a, y), result))]
    fn fixed(a: &T, y: bool) -> bool
    where
        T: P<Y = bool>,
    {
        Self::open(a, !y)
    }
}

fn main() {}
