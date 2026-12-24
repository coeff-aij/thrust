//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A default method's postcondition is checked once against the abstract predicate, so it
// has to hold for every implementor: `produces` is non-empty in the only impl here, but
// nothing in the trait says so, and the empty default body cannot establish it. As a required
// method, whose postcondition each impl proves, `nonempty` is accepted:
// `pass/traits/trait_assoc_type_spec.rs`.
use thrust_macros::{ensures, predicate};
use thrust_models::{exists, Model};
trait Source {
    type Item;

    #[predicate]
    fn produces(self, x: Self::Item) -> bool;

    #[ensures(exists(|x| Self::produces(*self, x)))]
    fn nonempty(&self) {}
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
        // x == self.v
        x == self.v
    }
}

fn main() {
    let s = S { v: 1 };
    s.nonempty();
}
