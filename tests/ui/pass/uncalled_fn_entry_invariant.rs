//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_CHECK_UNCALLED_FNS=1
// A function that no other code of the crate names is checked for every argument of which the
// type invariants of its parameters hold, as one marked `#[thrust::callable]` is: `check` and
// `half` may rely on `Even`'s invariant.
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
        assert!(self.n % 2 == 0);
    }
}

fn half(e: Even) -> u32 {
    assert!(e.n % 2 == 0);
    e.n / 2
}

fn main() {}
