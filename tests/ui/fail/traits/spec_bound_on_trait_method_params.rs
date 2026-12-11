//@compile-flags: -C debug-assertions=off

// Rejected, not Unsat. `<S as Tr>::m` calls `k.enumerate()`, whose spec needs `K: IteratorSpec`,
// a bound on the method's own type parameter; the help names the trait's declaration of `m`.

use thrust_models::{Model, model::Seq};
#[derive(PartialEq)]
struct Good;

impl Model for Good {
    type Ty = Self;
}

impl Iterator for Good {
    type Item = i64;

    fn next(&mut self) -> Option<i64> {
        None
    }
}

#[thrust_macros::context]
impl IteratorSpec for Good {
    #[thrust_macros::predicate]
    fn inv(self) -> bool {
        true
    }

    #[thrust_macros::predicate]
    fn produces(self, visited: Vec<i64>, o: Self) -> bool {
        visited.len() == 0
    }

    #[thrust_macros::predicate]
    fn completed(&mut self) -> bool {
        *self == !self
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(
        a: &Self,
        ab: Seq<<Self::Item as Model>::Ty>,
        b: &Self,
        bc: Seq<<Self::Item as Model>::Ty>,
        c: &Self,
    ) {
    }
}

trait Tr {
    fn m<K: Iterator<Item = i64> + Model>(k: K);
}

struct S;

impl Tr for S {
    fn m<K: Iterator<Item = i64> + Model>(k: K) { //~ ERROR: spec bound `K: IteratorSpec` is not stated
        let _ = k.enumerate();
    }
}

fn main() {
    S::m(Good);
}
