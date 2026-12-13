//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;
// A derived `clone` of a generic type keeps the invariant at an instance that has one, as a
// non-generic one does (`pass/type_invariant/derive_clone.rs`).
#[derive(Clone)]
struct W<T>(T);

impl<T: Model> Model for W<T> {
    type Ty = T::Ty;
}

impl Invariant for W<u32> {
    #[predicate]
    fn invariant(self) -> bool {
        self % 2 == 0
    }
}

#[requires(true)]
#[ensures(result % 2 == 0)]
fn get(w: &W<u32>) -> u32 {
    w.0
}

fn main() {
    let w = W(2u32);
    let v = w.clone();
    assert!(get(&v) % 2 == 0);
}
