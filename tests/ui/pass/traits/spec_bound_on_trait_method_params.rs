//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A trait impl's method cannot bound its own type parameters beyond the trait's declaration of
// the method (E0276), so a spec bound on them is stated in the declaration and then in the method.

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
    fn m<K: Iterator<Item = i64> + Model>(k: K)
    where
        K: IteratorSpec;
}

struct S;

impl Tr for S {
    fn m<K: Iterator<Item = i64> + Model>(k: K)
    where
        K: IteratorSpec,
    {
        let _ = k.enumerate();
    }
}

fn main() {
    S::m(Good);
}
