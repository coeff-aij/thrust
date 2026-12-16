//@compile-flags: -C debug-assertions=off

// Rejected, not Unsat. `W<J>::next` calls `j.enumerate()`, whose spec needs `J: IteratorSpec`,
// and its impl does not state it. The error is at the impl, whose where-clause takes the bound.
use thrust_macros::{context, ensures, predicate, requires};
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

impl IteratorSpec for Good {
    #[predicate]
    fn inv(self) -> bool {
        true
    }

    #[predicate]
    fn produces(self, visited: Vec<i64>, o: Self) -> bool {
        visited.len() == 0
    }

    #[predicate]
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

struct W<J>(Option<J>);

impl<J: Model> Model for W<J> {
    type Ty = Option<<J as Model>::Ty>;
}

impl<J: Iterator<Item = i64> + Model> Iterator for W<J> { //~ ERROR: spec bound `J: IteratorSpec` is not stated
    type Item = i64;

    fn next(&mut self) -> Option<i64> {
        if let Some(j) = self.0.take() {
            let _ = j.enumerate();
        }
        None
    }
}

impl<J: Iterator<Item = i64> + Model> IteratorSpec for W<J> {
    #[predicate]
    fn inv(self) -> bool {
        true
    }

    #[predicate]
    fn produces(self, visited: Vec<i64>, o: Self) -> bool {
        visited.len() == 0
    }

    #[predicate]
    fn completed(&mut self) -> bool {
        true
    }

    fn produces_refl(a: &Self) {}

    fn produces_trans(
        a: &Self,
        ab: Seq<Int>,
        b: &Self,
        bc: Seq<Int>,
        c: &Self,
    ) {
    }
}

#[context]
#[requires(I::inv(*it))]
#[ensures(true)]
fn step<I: IteratorSpec>(it: &mut I)
where
    I::Item: Model,
{
    let _ = it.next();
}

fn main() {
    let mut w = W(Some(Good));
    step(&mut w);
}
