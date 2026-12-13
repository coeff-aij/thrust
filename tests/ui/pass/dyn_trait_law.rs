//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A trait with a law is used at a type parameter, where each impl proves the law.
use thrust_macros::{ensures, law, predicate};
use thrust_models::Model;
trait Level {
    #[predicate]
    fn ok(self) -> bool
    where
        Self: Sized;

    #[law]
    #[ensures(Self::ok(*a))]
    fn always_ok(a: &Self)
    where
        Self: Sized;

    #[ensures(result >= 1)]
    fn level(&self) -> u32;
}

struct A;

impl Model for A {
    type Ty = A;
}

impl Level for A {
    #[predicate]
    fn ok(self) -> bool {
        true
    }

    fn always_ok(a: &A) {}

    fn level(&self) -> u32 {
        1
    }
}

#[ensures(result >= 1)]
fn level_of<T: Level>(s: &T) -> u32 {
    s.level()
}

fn main() {
    let a = A;
    assert!(level_of(&a) >= 1);
}
