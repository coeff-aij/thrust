//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The false law of `C<T, V>` is proved with that of `J<V>`, which is proved with those that come with
// `V: M`, that of `C<V::P, V>` among them. `J<V::P>` has its law from the same impl, but by the
// where-clause of `V::P`.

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

trait Flag: Model {
    #[predicate]
    fn p(x: i64) -> bool;
}

trait M: Flag {
    type Item: L;

    #[predicate]
    fn m(x: i64) -> bool;

    #[law]
    #[ensures(Self::m(x) && (Self::p(x) ==> <Self::Item as L>::r(x) && !<Self::Item as L>::q(x)))]
    fn value(x: i64) {}
}

trait N: Flag {
    type P: M;
}

#[lemma]
#[requires(true)]
#[ensures(T::m(x) || !T::m(x))]
fn mention<T: M>(x: i64) {}

struct J<T>(T);

impl<T: Model> Model for J<T> {
    type Ty = J<T::Ty>;
}

#[context]
impl<U: M> L for J<U> {
    #[predicate]
    fn r(x: i64) -> bool {
        U::p(x)
    }
    #[predicate]
    fn q(x: i64) -> bool {
        false
    }

    #[law]
    fn always(x: i64) {
        mention::<U>(x);
    }
}

struct C<T, V>(T, V);

impl<T: Model, V: Model> Model for C<T, V> {
    type Ty = C<T::Ty, V::Ty>;
}

#[context]
impl<T: M, V: M> L for C<T, V> {
    #[predicate]
    fn r(x: i64) -> bool {
        V::p(x)
    }
    #[predicate]
    fn q(x: i64) -> bool {
        false
    }

    #[law]
    fn always(x: i64) {
        by_law::<J<V>>(x);
        by_law::<J<T>>(x);
    }
}

#[context]
impl<V: N> M for V { //~ ERROR: a law may be proved by itself
    type Item = C<<V as N>::P, V>;

    #[predicate]
    fn m(x: i64) -> bool {
        true
    }
}

struct Z;

impl Model for Z {
    type Ty = Z;
}

impl Flag for Z {
    #[predicate]
    fn p(x: i64) -> bool {
        false
    }
}

impl M for Z {
    type Item = u8;

    #[predicate]
    fn m(x: i64) -> bool {
        true
    }
}

struct X;

impl Model for X {
    type Ty = X;
}

impl Flag for X {
    #[predicate]
    fn p(x: i64) -> bool {
        true
    }
}

impl N for X {
    type P = Z;
}

fn main() {
    client::<C<Z, X>>(1);
}
