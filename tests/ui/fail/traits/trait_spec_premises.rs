//@compile-flags: -C debug-assertions=off

// Rejected, not Unsat. `make` calls `Bag::from_iter` at its type parameter `J` without the spec
// bounds of `FromIterator::from_iter`'s specification, which `Bag`'s impl takes as premises.

use thrust_models::{Model, model::{Int, Seq}};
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

struct Bag(Vec<i64>);

impl Model for Bag {
    type Ty = (Seq<Int>,);
}

// `J` is `from_iter`'s own type parameter, so the impl cannot bound it (E0276); the bounds
// `Vec::from_iter` needs are premises taken from the specification of `FromIterator::from_iter`.
impl FromIterator<i64> for Bag {
    fn from_iter<J: IntoIterator<Item = i64>>(iter: J) -> Self {
        Bag(Vec::from_iter(iter))
    }
}

#[thrust_macros::context]
impl FromIteratorSpec<i64> for Bag {
    #[thrust_macros::predicate]
    fn from_iter_post(prod: Vec<i64>, res: Self) -> bool {
        res.0 == prod
    }
}

fn make<J: IntoIterator<Item = i64>>(j: J) -> Bag { //~ ERROR: spec bound `J: IntoIteratorSpec` is not stated
    Bag::from_iter(j)
    //~^^ ERROR: `<J as std::iter::IntoIterator>::IntoIter: IteratorSpec` is not stated
}

fn main() {
    let mut v: Vec<i64> = Vec::new();
    v.push(1);
    let b = make(v);
    assert!(b.0.len() == 1);
}
