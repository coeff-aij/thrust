//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_CHECK_UNCALLED_FNS=1
// `check`, which no other code of the crate names, may rely on `Even`'s invariant and nothing
// more, so its assertion fails at an `n` that is even but not a multiple of 4.
use thrust_macros::predicate;
use thrust_models::Model;

struct Even {
    n: u32,
}

impl Model for Even {
    type Ty = Self;
}

impl Invariant for Even {
    #[predicate]
    fn invariant(self) -> bool {
        self.n % 2 == 0
    }
}

impl Even {
    fn check(&self) {
        assert!(self.n % 4 == 0);
    }
}

fn main() {}
