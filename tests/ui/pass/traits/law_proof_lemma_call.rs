//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `fail/traits/law_proof_lemma_call.rs`: a lemma that uses the law at its type
// parameter, through another lemma, serves the proof of an impl for a type that wraps it, called
// at the wrapped type.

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
impl<T: Tagged> Tagged for Wrap<T> {
    fn all_small(a: &Wrap<T>, b: &Wrap<T>) {
        helper::<T>(&a.0, &b.0)
    }
}

#[context]
#[requires(T::small(*a))]
#[ensures(true)]
fn f<T: Tagged + PartialEq>(a: &T, b: &T) {
    assert!(*a == *b);
}

fn main() {}
