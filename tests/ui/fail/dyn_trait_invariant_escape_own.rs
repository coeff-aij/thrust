//@error-in-other-file: its invariant is not ensured after
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// As `dyn_trait_invariant_escape`, with the contract of `get` on the impl, not on the trait: it
// does not ensure `C`'s invariant either (its borrow outlives the call), so packing `C` is
// rejected.
use thrust_macros::predicate;
use thrust_models::Model;
trait Counter {
    fn get(&mut self) -> &mut u32;

    #[thrust_macros::ensures(result <= 100)]
    fn bump(&mut self) -> u32;
}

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

impl Counter for C {
    #[thrust_macros::ensures(true)]
    fn get(&mut self) -> &mut u32 {
        &mut self.n
    }

    fn bump(&mut self) -> u32 {
        if self.n % 2 == 1 {
            100
        } else {
            0
        }
    }
}

fn main() {
    let mut c = C { n: 2 };
    let d: &mut dyn Counter = &mut c;
    let r = d.bump();
    assert!(r <= 100);
}
