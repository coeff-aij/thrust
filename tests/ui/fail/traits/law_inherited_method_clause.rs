//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An inherited law is proved from what the impl says of its parameters alone. `m`, whose own
// `where` says that `X` is `i64`, need not be callable where the law is used. Here `W<T>` is
// an `L` for every `T: Tr`, also where `T::A` is `bool`.

use thrust_macros::{ensures, law, predicate};
use thrust_models::Model;

trait Q: Model {
    #[predicate]
    fn q(self) -> bool;
}

impl Q for i64 {
    #[predicate]
    fn q(self) -> bool {
        true
    }
}

impl Q for bool {
    #[predicate]
    fn q(self) -> bool {
        false
    }
}

trait Tr {
    type A: Q;
}

struct W<T>(std::marker::PhantomData<T>);

trait L {
    type X: Q;

    fn m(&self)
    where
        Self: L<X = i64>;

    #[law]
    #[ensures(<Self::X as Q>::q(*x))]
    fn always(x: &Self::X) {}
}

impl<T: Tr> L for W<T> {
    type X = T::A;

    fn m(&self)
    where
        Self: L<X = i64>,
    {
    }
}

fn main() {}
