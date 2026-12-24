//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `fail/traits/law_proof_uninhabited.rs`: the `otherwise` arm of an exhaustive match,
// which rustc ends in `Unreachable`, is unreachable in the logic too, so the proof verifies.

use thrust_macros::{context, ensures, law, lemma, predicate, requires};
use thrust_models::exists;
use thrust_models::Model;

trait Absurd
where
    Self: Model,
{
    #[predicate]
    fn tag(self) -> bool;

    #[law]
    #[requires(true)]
    #[ensures(Self::tag(*a))]
    fn absurd(a: &Self);
}

enum E {
    A,
    B,
}

struct S(E);

impl Model for S {
    type Ty = S;
}

#[lemma]
#[requires(true)]
#[ensures(true)]
fn at_a() {}

#[lemma]
#[requires(true)]
#[ensures(true)]
fn at_b() {}

impl Absurd for S {
    #[predicate]
    fn tag(self) -> bool {
        true
    }

    fn absurd(a: &S) {
        match a.0 {
            E::A => at_a(),
            E::B => at_b(),
        }
    }
}

#[context]
#[requires(exists(|y| T::tag(y)) && n == 0)]
#[ensures(true)]
fn f<T: Absurd>(n: i64) {
    assert!(n == 0);
}

fn main() {
    f::<S>(0);
}
