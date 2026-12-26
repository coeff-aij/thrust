//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The impl for `T: S2` takes the law of `W<T>` from the impl for `T: S1`, whose proof takes that of
// `T: S1`. The blanket impl gives it, by the law of `W<T>`, which does not hold.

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

trait S1: Model {
    #[predicate]
    fn sr(x: i64) -> bool;
    #[predicate]
    fn sq(x: i64) -> bool;

    #[law]
    #[ensures(Self::sr(x) ==> Self::sq(x))]
    fn s_law(x: i64) {}
}

trait S2: Model {}

#[lemma]
#[requires(true)]
#[ensures(U::sr(x) ==> U::sq(x))]
fn by_s<U: S1>(x: i64) {}

struct W<T>(T);

impl<T: Model> Model for W<T> {
    type Ty = W<T::Ty>;
}

#[context]
impl<T: S1> L for W<T> {
    #[predicate]
    fn r(x: i64) -> bool {
        T::sr(x)
    }
    #[predicate]
    fn q(x: i64) -> bool {
        T::sq(x)
    }

    #[law]
    fn always(x: i64) {
        by_s::<T>(x);
    }
}

impl<T: S2> L for W<T> {} //~ ERROR: a law may be proved by itself

#[context]
impl<T: S2> S1 for T {
    #[predicate]
    fn sr(x: i64) -> bool {
        true
    }
    #[predicate]
    fn sq(x: i64) -> bool {
        false
    }

    #[law]
    fn s_law(x: i64) {
        by_law::<W<T>>(x);
    }
}

struct X;

impl Model for X {
    type Ty = X;
}

impl S2 for X {}

fn main() {
    client::<W<X>>(1);
}
