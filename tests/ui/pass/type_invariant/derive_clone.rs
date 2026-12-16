//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;
// A derived `clone` keeps the invariant: its contract makes the result's model that of `*self`,
// whose invariant it requires (unlike a derived `Default`, `fail/type_invariant/derive_default.rs`).
#[derive(Clone)]
struct D {
    n: u32,
}

impl Model for D {
    type Ty = Self;
}

impl Invariant for D {
    #[predicate]
    fn invariant(self) -> bool {
        self.n % 2 == 0
    }
}

#[requires(true)]
#[ensures(result % 2 == 0)]
fn get(d: &D) -> u32 {
    d.n
}

fn main() {
    let d = D { n: 2 };
    let e = d.clone();
    assert!(get(&e) % 2 == 0);
}
