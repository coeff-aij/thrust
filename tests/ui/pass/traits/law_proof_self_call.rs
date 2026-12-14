//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `fail/traits/law_proof_self_call.rs`: an impl for a type that wraps a type
// parameter proves a law by the law at that parameter.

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
impl<T: Tagged> Tagged for Wrap<T> {
    fn all_small(a: &Wrap<T>, b: &Wrap<T>) {
        <T as Tagged>::all_small(&a.0, &b.0)
    }
}

#[context]
#[requires(T::small(*a))]
#[ensures(true)]
fn f<T: Tagged + PartialEq>(a: &T, b: &T) {
    assert!(*a == *b);
}

fn main() {}
