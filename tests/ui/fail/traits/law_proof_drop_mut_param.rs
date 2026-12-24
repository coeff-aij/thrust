//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables

// The drop of a law's parameter in its proof does not resolve it: a law is assumed of every pair
// of a current and a final value.
use thrust_macros::{ensures, law, predicate, requires};
use thrust_models::model::{Int, Mut};
use thrust_models::Model;

trait Holds: Model {
    #[predicate]
    fn holds(x: Mut<Int>) -> bool;

    #[law]
    #[requires(true)]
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
