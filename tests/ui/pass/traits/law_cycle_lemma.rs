//@check-pass
//@compile-flags: -C debug-assertions=off -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The proof of a law at `i64` calls a lemma that is proved by the same law at `u8`, whose proof takes
// no law. `fail/traits/law_cycle_lemma.rs` calls it at `i64`.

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
impl L for u8 {
    #[predicate]
    fn r() -> bool {
        true
    }
    #[predicate]
    fn q() -> bool {
        true
    }
}

#[context]
impl L for i64 {
    #[predicate]
    fn r() -> bool {
        true
    }
    #[predicate]
    fn q() -> bool {
        <u8 as L>::q()
    }

    #[law]
    fn always() {
        by_law::<u8>()
    }
}

#[requires(U::r())]
#[ensures(U::q())]
fn client<U: L>() {}

fn main() {
    client::<i64>();
}
