//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, predicate};
use thrust_models::{exists, Model};
trait Source {
    type Item;

    #[predicate]
    fn produces(self, x: Self::Item) -> bool;

    #[ensures(exists(|x| Self::produces(*self, x)))]
    fn nonempty(&self);
}

#[derive(PartialEq)]
struct S {
    v: i64,
}

impl Model for S {
    type Ty = S;
}

impl Source for S {
    type Item = i64;

    #[predicate]
    fn produces(self, x: Self::Item) -> bool {
        "false";
        false
    }

    fn nonempty(&self) {}
}

fn main() {
    let s = S { v: 1 };
    s.nonempty();
}
