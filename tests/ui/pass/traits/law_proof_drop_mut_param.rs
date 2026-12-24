//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables

// The drop of a law's parameter in its proof gives nothing: the law's `requires` has to.
use thrust_macros::{ensures, law, predicate, requires};
use thrust_models::model::{Int, Mut};
use thrust_models::Model;

trait Holds: Model {
    #[predicate]
    fn holds(x: Mut<Int>) -> bool;

    #[law]
    #[requires(*x == !x)]
    #[ensures(Self::holds(x))]
    fn always(x: Mut<Int>);
}

struct S;

impl Model for S {
    type Ty = S;
}

impl Holds for S {
    #[predicate]
    fn holds(x: Mut<Int>) -> bool {
        *x == !x
    }

    fn always(x: Mut<Int>) {}
}

fn main() {}
