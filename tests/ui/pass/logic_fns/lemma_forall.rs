//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
// `use_lemma!(forall(|xs| lemma(args)))` assumes the lemma's contract at every value of the binders:
// `dbl` is opaque, so its facts come only from the lemmas, which reveal it. An argument that
// names no binder is evaluated before the use; a binder's facts (`>= 0` of a `usize`) and the
// lemma's precondition are premises of the fact.

use thrust_macros::{ensures, proof_assert, requires};
use thrust_models::Model;
use thrust_models::forall;
use thrust_models::model::UInt;

mod arith {
    use crate::thrust_models::Model;
    use thrust_macros::{ensures, lemma, logic, predicate, requires};
    use crate::thrust_models::model::Int;

    #[logic]
    #[thrust::opaque]
    pub fn dbl(n: usize) -> usize {
        n + n
    }

    #[predicate]
    #[thrust::opaque]
    pub fn nonneg(x: Int) -> bool {
        x >= 0
    }

    // `n >= 0`, a fact of `n`'s type, is what proves it.
    #[thrust::reveal]
    #[lemma]
    #[requires(x <= n && n <= x)]
    #[ensures(nonneg(x))]
    pub fn nat_bound(n: usize, x: i64) {}

    #[thrust::reveal]
    #[lemma]
    #[requires(true)]
    #[ensures(n <= dbl(n))]
    pub fn dbl_ge(n: usize) {}

    #[thrust::reveal]
    #[lemma]
    #[requires(a < b)]
    #[ensures(dbl(a) < dbl(b))]
    pub fn dbl_mono(a: usize, b: usize) {}

    // Generic in the value it ignores: the fact holds at each instance of `T`.
    #[thrust::reveal]
    #[lemma]
    #[requires(true)]
    #[ensures(dbl(n) == n + n)]
    pub fn dbl_at<T: Model>(_x: T, n: usize) {}
}

use arith::{dbl, dbl_at, dbl_ge, dbl_mono, nat_bound, nonneg};

// Every value of the binder, no argument evaluated before.
#[requires(true)]
#[ensures(forall(|k: UInt| 0 <= k ==> k <= dbl(k)))]
fn every_value() {
    thrust_macros::use_lemma!(forall(|m: usize| dbl_ge(m)));
}

// The precondition is a premise: the fact is `a < m ==> dbl(a) < dbl(m)`, with `a` evaluated
// before the use.
#[requires(true)]
#[ensures(forall(|k: UInt| 0 <= k && a < k ==> dbl(a) < dbl(k)))]
fn with_requires(a: usize) {
    thrust_macros::use_lemma!(forall(|m: usize| dbl_mono(a, m)));
}

// A generic lemma at the caller's type parameter, its other argument evaluated before the use.
#[requires(true)]
#[ensures(forall(|k: UInt| 0 <= k ==> dbl(k) == k + k))]
fn generic<T: Model + Copy>(x: T) {
    thrust_macros::use_lemma!(forall(|m: usize| dbl_at::<T>(x, m)));
}

// A `usize` binder ranges over the values `>= 0`: here `x`, which is one of them
// (`fail/logic_fns/lemma_forall_binder_facts.rs` leaves `x` negative).
#[requires(x >= 0)]
#[ensures(nonneg(x))]
fn binder_facts(x: i64) {
    thrust_macros::use_lemma!(forall(|m: usize| nat_bound(m, x)));
}

// In a closure, over a captured value.
#[requires(true)]
#[ensures(result)]
fn in_closure(a: usize) -> bool {
    let check = |b: usize| {
        thrust_macros::use_lemma!(forall(|m: usize| dbl_mono(b, m)));
        proof_assert!(|b: usize| forall(|k: UInt| 0 <= k && b < k ==> dbl(b) < dbl(k)));
        true
    };
    check(a)
}

// A binder named like a variable in scope is the binder; the variable is not touched.
#[requires(m == 3)]
#[ensures(forall(|k: UInt| 0 <= k ==> k <= dbl(k)))]
fn shadowing(m: usize) {
    thrust_macros::use_lemma!(forall(|m: usize| dbl_ge(m)));
    proof_assert!(|m: usize| m == 3);
    let _read = m;
}

// A binder the call does not use is accepted: the fact is the lemma's contract at the others.
#[requires(true)]
#[ensures(forall(|k: UInt| 0 <= k ==> k <= dbl(k)))]
fn unused_binder() {
    thrust_macros::use_lemma!(forall(|_u: i64, m: usize| dbl_ge(m)));
}

fn main() {
    every_value();
    with_requires(2);
    generic(1i64);
    binder_facts(5);
    in_closure(4);
    shadowing(3);
    unused_binder();
}
