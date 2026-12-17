//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;
// In a crate with an `Invariant` impl, generic bodies are analyzed at each instance a call
// reaches, and one with a written contract is verified over its type parameters as well.
struct C {
    n: u32,
}

impl Model for C {
    type Ty = Self;
}

impl Invariant for C {
    #[predicate]
    fn invariant(self) -> bool {
        self.n % 2 == 0
    }
}

// Nothing calls `f`; its written contract is still verified once over `T`.
#[requires(true)]
#[ensures(false)]
fn f<T>(x: T) {}

fn main() {}
