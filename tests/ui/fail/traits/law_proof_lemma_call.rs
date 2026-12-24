//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A law's proof calls a lemma that uses the law at the lemma's type parameter, through another
// lemma whose arguments are substituted in turn. Called at the blanket impl's self type, the
// lemma uses the law being proved, as the direct call of `fail/traits/law_proof_self_call.rs`
// does. Accepting it would prove the law, which does not hold of `i64`, and `f(&1i64, &2i64)`
// would verify and panic.

use thrust_macros::{context, ensures, law, lemma, predicate, requires};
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

#[lemma]
#[requires(true)]
#[ensures(B::small(*b) && *b == *c)]
fn inner<A, B: Tagged>(a: &A, b: &B, c: &B) {
    <B as Tagged>::all_small(b, c)
}

#[lemma]
#[requires(true)]
#[ensures(T::small(*a) && *a == *b)]
fn helper<T: Tagged>(a: &T, b: &T) {
    inner::<i64, T>(&0i64, a, b)
}

#[context]
impl<T: Base + Model> Tagged for T {
    fn all_small(a: &T, b: &T) {
        helper::<T>(a, b) //~ ERROR: a law's proof uses a law only at a type parameter strictly inside the impl's self type
    }
}

#[context]
#[requires(T::small(*a))]
#[ensures(true)]
fn f<T: Tagged + PartialEq>(a: &T, b: &T) {
    assert!(*a == *b);
}

fn main() {}
