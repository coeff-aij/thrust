//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The proof for `S<V<T>>` takes the law of `S<P<T>>`, which holds by the general impl. At `X` the impl for
// `T: Tag2` specializes that and has a law of its own, which does not hold and is proved with that of
// `S<V<X>>`.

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

struct V<T>(T);

impl<T: Model> Model for V<T> {
    type Ty = V<T::Ty>;
}

struct P<T>(T);

impl<T: Model> Model for P<T> {
    type Ty = P<T::Ty>;
}

struct S<T>(T);

impl<T: Model> Model for S<T> {
    type Ty = S<T::Ty>;
}

trait Tag1: Model {
    #[predicate]
    fn n(x: i64) -> bool;

    #[law]
    #[ensures(Self::n(x) && <S<P<Self>> as L>::r(x) && !<S<P<Self>> as L>::q(x))]
    fn value(x: i64) {}
}

trait Tag2: Model {
    #[predicate]
    fn n(x: i64) -> bool;

    #[law]
    #[ensures(Self::n(x) && <S<V<Self>> as L>::r(x) && !<S<V<Self>> as L>::q(x))]
    fn value(x: i64) {}
}

#[lemma]
#[requires(true)]
#[ensures(T::n(x) || !T::n(x))]
fn mention_1<T: Tag1>(x: i64) {}

#[lemma]
#[requires(true)]
#[ensures(T::n(x) || !T::n(x))]
fn mention_2<T: Tag2>(x: i64) {}

#[context]
impl<T: Model> L for S<T> {
    #[predicate]
    default fn r(x: i64) -> bool {
        false
    }
    #[predicate]
    default fn q(x: i64) -> bool {
        false
    }

    #[law]
    #[thrust::trusted]
    default fn always(x: i64) {}
}

#[context]
impl<T: Tag1> L for S<V<T>> {
    #[predicate]
    fn r(x: i64) -> bool {
        true
    }
    #[predicate]
    fn q(x: i64) -> bool {
        false
    }

    #[law]
    fn always(x: i64) {
        mention_1::<T>(x);
        by_law::<S<P<T>>>(x); //~ ERROR: cannot tell which impl gives the laws of
    }
}

#[context]
impl<T: Tag2> L for S<P<T>> {
    #[predicate]
    fn r(x: i64) -> bool {
        true
    }
    #[predicate]
    fn q(x: i64) -> bool {
        false
    }

    #[law]
    fn always(x: i64) {
        mention_2::<T>(x);
        by_law::<S<V<T>>>(x); //~ ERROR: cannot tell which impl gives the laws of
    }
}

struct X;

impl Model for X {
    type Ty = X;
}

impl Tag1 for X {
    #[predicate]
    fn n(x: i64) -> bool {
        true
    }
}

impl Tag2 for X {
    #[predicate]
    fn n(x: i64) -> bool {
        true
    }
}

fn main() {
    client::<S<V<X>>>(1);
}
