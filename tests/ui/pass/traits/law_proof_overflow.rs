//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_CHECK_OVERFLOW=conversions

// The arithmetic of a law's proof has to be in the type's range.
use thrust_macros::{ensures, law, predicate, requires};
use thrust_models::Model;

trait Holds: Model {
    #[predicate]
    fn holds(x: u8) -> bool;

    #[law]
    #[requires(x < 255)]
    #[ensures(Self::holds(x))]
    fn always(x: u8);
}

struct S;

impl Model for S {
    type Ty = S;
}

impl Holds for S {
    #[predicate]
    fn holds(x: u8) -> bool {
        x < 255
    }

    fn always(x: u8) {
        let _y = x + 1;
    }
}

fn main() {}
