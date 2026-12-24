//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables

// rustc reads the field of `Ok` without a test where `Err` has no values. A law is assumed of every
// value of the sort, which has `Err(())`, so the read in its proof does not give the variant.
use std::convert::Infallible;
use thrust_macros::{ensures, law, predicate, requires};
use thrust_models::Model;

trait Holds: Model {
    #[predicate]
    fn holds(x: Result<i64, Infallible>) -> bool;

    #[law]
    #[requires(true)]
    #[ensures(Self::holds(x))]
    fn always(x: Result<i64, Infallible>);
}

struct S;

impl Model for S {
    type Ty = S;
}

impl Holds for S {
    #[predicate]
    fn holds(x: Result<i64, Infallible>) -> bool {
        match x {
            Ok(_) => true,
            Err(_) => false,
        }
    }

    fn always(x: Result<i64, Infallible>) {
        let Ok(n) = x;
    }
}

fn main() {}
