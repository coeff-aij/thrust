//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables -A unreachable-code

// rustc gives a call no return block where its result type has no values: the premise of a law has
// to exclude it in the proof.
use std::convert::Infallible;
use thrust_macros::{ensures, law, lemma, predicate, requires};
use thrust_models::Model;

trait Holds: Model {
    #[predicate]
    fn holds(x: Infallible) -> bool;

    #[law]
    #[requires(false)]
    #[ensures(Self::holds(x))]
    fn always(x: Infallible);
}

#[lemma]
#[requires(true)]
#[ensures(true)]
fn same(x: Infallible) -> Infallible {
    x
}

struct S;

impl Model for S {
    type Ty = S;
}

impl Holds for S {
    #[predicate]
    fn holds(x: Infallible) -> bool {
        false
    }

    fn always(x: Infallible) {
        same(x);
    }
}

fn main() {}
