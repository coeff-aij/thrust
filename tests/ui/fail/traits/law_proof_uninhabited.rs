//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `S` has no value, so `match a.0 {}` ends the proof in `Unreachable`. The law is assumed of every
// value of `T`'s sort, which is never empty, so a proof must show such a block unreachable in the
// logic. Accepting it would let any law hold of `S`; with `ensures(false)`, every `f<T: Absurd>`
// would verify.

#![feature(never_type)]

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

struct S(!);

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
        match a.0 {}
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
