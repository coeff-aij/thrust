//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A blanket impl's self type is a type parameter, and its proof of a law calls the law it proves
// when it calls the law at that parameter: the call is rejected as at `Self`. Accepting it would
// prove the law, which does not hold of `i64`, and `f(&1i64, &2i64)` would verify and panic.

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

trait Base {}

impl Base for i64 {}

#[derive(PartialEq)]
struct Wrap<T>(T);

impl<T: Model> Model for Wrap<T> {
    type Ty = Wrap<T::Ty>;
}

#[context]
impl<T: Base + Model> Tagged for T {
    fn all_small(a: &T, b: &T) {
        <T as Tagged>::all_small(a, b) //~ ERROR: a law's proof uses a law only at a type parameter strictly inside the impl's self type
    }
}

#[context]
#[requires(T::small(*a))]
#[ensures(true)]
fn f<T: Tagged + PartialEq>(a: &T, b: &T) {
    assert!(*a == *b);
}

fn main() {}
