//@compile-flags: -C debug-assertions=off -A dead_code -A unused_variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The law of `C`, which does not hold, is proved with that of `A<2>`, which is proved with that of `C`. The
// same impl gives the law of `A<1>`, which holds.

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

trait M: Model {
    type Item: L;
}

struct A<const N: usize>;

impl<const N: usize> Model for A<N> {
    type Ty = A<N>;
}

#[context]
impl<const N: usize> L for A<N>
where
    A<N>: M,
{
    #[predicate]
    fn r(x: i64) -> bool {
        <<A<N> as M>::Item as L>::r(x)
    }
    #[predicate]
    fn q(x: i64) -> bool {
        <<A<N> as M>::Item as L>::q(x)
    }

    #[law]
    fn always(x: i64) {
        by_law::<<A<N> as M>::Item>(x);
    }
}

struct C;

impl Model for C {
    type Ty = C;
}

impl M for A<1> {
    type Item = u8;
}

impl M for A<2> {
    type Item = C;
}

#[context]
impl L for C { //~ ERROR: a law may be proved by itself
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
        by_law::<A<2>>(x);
        by_law::<A<1>>(x);
    }
}

fn main() {
    client::<C>(1);
}
