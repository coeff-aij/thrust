//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An impl with a const parameter inherits a law, which names a lifetime of its own in a bound, and
// takes the trait's contract of `get`. Neither holds of `S<N>`.

use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::Model;

trait L: Model {
    #[predicate]
    fn r(self) -> bool;

    #[law]
    #[ensures(Self::r(*x))]
    fn always<'a>(x: &'a Self)
    where
        Self: 'a,
    {
    }

    #[requires(true)]
    #[ensures(Self::r(*self))]
    fn get(&self) -> i64;
}

struct S<const N: usize>(i64);

impl<const N: usize> Model for S<N> {
    type Ty = S<N>;
}

#[context]
impl<const N: usize> L for S<N> {
    #[predicate]
    fn r(self) -> bool {
        false
    }

    fn get(&self) -> i64 {
        self.0
    }
}

impl L for i64 {
    #[predicate]
    fn r(self) -> bool {
        true
    }

    fn get(&self) -> i64 {
        *self
    }
}

#[context]
#[requires(true)]
#[ensures(T::r(*x))]
fn f<T: L>(x: &T) {}

fn main() {
    f(&S::<3>(1));
    f(&2i64);
}
