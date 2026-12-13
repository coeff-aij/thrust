//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A generic impl method's spec bound is stated on its impl, the item whose where-clause a trait
// impl's method takes, so rustc checks it at every instance, also one reached only through a trait
// method called at a type parameter (`step`'s `it.next()` at `W<Good>`).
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

impl<J: Iterator<Item = i64> + IteratorSpec> Iterator for W<J> {
    type Item = i64;

    fn next(&mut self) -> Option<i64> {
        if let Some(j) = self.0.take() {
            let _ = j.enumerate();
        }
        None
    }
}

impl<J: Iterator<Item = i64> + IteratorSpec> IteratorSpec for W<J> {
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
