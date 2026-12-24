//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A lemma is proved by the law of its type parameter, and the law's proof at `i64` calls it at
// `i64`: the law, which does not hold of `i64`, would be proved by itself.

use thrust_macros::{context, ensures, law, lemma, predicate, requires};

trait L {
    #[predicate]
    fn r() -> bool;
    #[predicate]
    fn q() -> bool;

    #[law]
    #[ensures(Self::r() ==> Self::q())]
    fn always() {}
}

#[lemma]
#[requires(true)]
#[ensures(U::r() ==> U::q())]
fn by_law<U: L>() {}

#[context]
impl L for i64 { //~ ERROR: the proof of the laws of `<i64 as L>` rests on these laws
    #[predicate]
    fn r() -> bool {
        true
    }
    #[predicate]
    fn q() -> bool {
        false
    }

    #[law]
    fn always() {
        by_law::<i64>()
    }
}

#[requires(U::r())]
#[ensures(U::q())]
fn client<U: L>() {}

fn main() {
    client::<i64>();
}
