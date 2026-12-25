//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The proof for `T: N` takes the law of `<W<T> as M>::Item`, which at `X` is that of `V<X>`, by the
// impl for `T: P`: the false law of `X: P` would be proved by itself. Which impl it is the proof does not
// see.

#![feature(specialization)]
#![allow(incomplete_features)]

use thrust_macros::{context, ensures, law, lemma, predicate, requires};
use thrust_models::Model;

trait L: Model {
    #[predicate]
    fn r(x: i64) -> bool;
    #[predicate]
    fn q(x: i64) -> bool;

    #[law]
    #[ensures(Self::r(x) ==> Self::q(x))]
    fn always(x: i64) {}
}

#[lemma]
#[requires(true)]
#[ensures(U::r(x) ==> U::q(x))]
fn by_law<U: L>(x: i64) {}

#[requires(U::r(x))]
#[ensures(U::q(x))]
fn client<U: L>(x: i64) {}

impl L for u8 {
    #[predicate]
    fn r(x: i64) -> bool {
        true
    }
    #[predicate]
    fn q(x: i64) -> bool {
        true
    }
}

trait P: Model {
    #[predicate]
    fn pr(x: i64) -> bool;
    #[predicate]
    fn pq(x: i64) -> bool;

    #[law]
    #[ensures(Self::pr(x) ==> Self::pq(x))]
    fn p_law(x: i64) {}
}

trait N: Model {
    #[predicate]
    fn nr(x: i64) -> bool;
    #[predicate]
    fn nq(x: i64) -> bool;

    #[law]
    #[ensures(Self::nr(x) ==> Self::nq(x))]
    fn n_law(x: i64) {}
}

#[lemma]
#[requires(true)]
#[ensures(U::nr(x) ==> U::nq(x))]
fn by_n<U: N>(x: i64) {}

#[lemma]
#[requires(true)]
#[ensures(U::pr(x) ==> U::pq(x))]
fn by_p<U: P>(x: i64) {}

trait M: Model {
    type Item: L;
}

struct W<T>(T);

impl<T: Model> Model for W<T> {
    type Ty = W<T::Ty>;
}

struct V<T>(T);

impl<T: Model> Model for V<T> {
    type Ty = V<T::Ty>;
}

impl<T: Model> M for W<T> {
    default type Item = u8; //~ ERROR: an associated type that laws come with cannot be `default`
}

impl<T: P> M for W<T> {
    type Item = V<T>;
}

#[context]
impl<T: P> L for V<T> {
    #[predicate]
    fn r(x: i64) -> bool {
        T::pr(x)
    }
    #[predicate]
    fn q(x: i64) -> bool {
        T::pq(x)
    }

    #[law]
    fn always(x: i64) {
        by_p::<T>(x);
    }
}

#[lemma]
#[requires(true)]
#[ensures(<S::Item as L>::r(x) ==> <S::Item as L>::q(x))]
fn through<S: M>(x: i64) {}

#[context]
impl<T: Model> N for T {
    #[predicate]
    fn nr(x: i64) -> bool {
        <<W<T> as M>::Item as L>::r(x)
    }
    #[predicate]
    fn nq(x: i64) -> bool {
        <<W<T> as M>::Item as L>::q(x)
    }

    #[law]
    fn n_law(x: i64) {
        through::<W<T>>(x);
    }
}

struct X;

impl Model for X {
    type Ty = X;
}

#[context]
impl P for X {
    #[predicate]
    fn pr(x: i64) -> bool {
        true
    }
    #[predicate]
    fn pq(x: i64) -> bool {
        false
    }

    #[law]
    fn p_law(x: i64) {
        by_n::<X>(x);
    }
}

#[requires(U::pr(x))]
#[ensures(U::pq(x))]
fn client_p<U: P>(x: i64) {}

fn main() {
    client_p::<X>(1);
}
