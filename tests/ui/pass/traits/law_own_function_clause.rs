//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A law is read under the clauses of the function that uses it: under `T: P<Y = bool>`, `plaw` says
// that `p` holds nowhere. Each method that relies on it here states the clause.

use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::Model;

trait Q: Model {
    #[predicate]
    fn q(self) -> bool;
}

impl Q for bool {
    #[predicate]
    fn q(self) -> bool {
        false
    }
}

trait P: Model {
    type Y: Q;

    #[predicate]
    fn p(self) -> bool;

    #[law]
    #[ensures(!Self::p(*a) || <Self::Y as Q>::q(*y))]
    fn plaw(a: &Self, y: &Self::Y) {}
}

struct B<T>(T);

impl<T: Model> Model for B<T> {
    type Ty = B<T::Ty>;
}

#[context]
impl<T: P> B<T> {
    #[predicate]
    fn r(self) -> bool {
        T::p(self.0)
    }

    #[requires(true)]
    #[ensures(!Self::r(*self))]
    pub fn never(&self)
    where
        T: P<Y = bool>,
    {
    }

    #[requires(Self::r(*self))]
    #[ensures(true)]
    pub fn unreachable(&self)
    where
        T: P<Y = bool>,
    {
        self.never();
        assert!(false);
    }

    #[requires(Self::r(*self))]
    #[ensures(true)]
    pub fn reachable(&self)
    where
        T: P<Y = bool>,
    {
        assert!(false);
    }
}

fn main() {}
