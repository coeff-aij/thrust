//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An impl that defines no function inherits the trait's laws, and they are checked at it as at
// any other impl, since a generic caller assumes them.
// Fail twin: a law that does not hold of `i64`.

use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::Model;

trait Tagged
where
    Self: Model,
{
    #[predicate]
    fn small(self) -> bool {
        true
    }

    #[law]
    #[requires(true)]
    #[ensures(Self::small(*a) && *a == *b)]
    fn all_small(a: &Self, b: &Self) {}
}

impl Tagged for i64 {}

#[context]
#[requires(T::small(*a))]
#[ensures(true)]
fn f<T: Tagged + PartialEq>(a: &T, b: &T) {
    assert!(*a == *b);
}

fn main() {
    f(&1i64, &2i64);
}
