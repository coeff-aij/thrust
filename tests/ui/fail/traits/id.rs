//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, predicate, requires};
use thrust_models::{Model, model::Mut};
use thrust_models::forall;

trait Iterator {
    type Item;

    #[requires(Self::invariant(*self))]
    #[ensures(Self::invariant(!self))]
    #[ensures(result == None ==> Self::completed(self))]
    #[ensures(forall(|i| result == Some(i) ==> Self::step(*self, i, !self)))]
    fn next(&mut self) -> Option<Self::Item>;

    #[predicate]
    fn invariant(self) -> bool;
    #[predicate]
    fn completed(&mut self) -> bool;
    #[predicate]
    fn step(self, item: Self::Item, dist: Self) -> bool;
}

pub struct Id<I> {
    iter: I,
}

impl<I: Model> Model for Id<I> {
    type Ty = Id<<I as Model>::Ty>;
}

impl<I> Iterator for Id<I>
where
    I: Iterator + Model,
    <I as Iterator>::Item: Model,
    <<I as Iterator>::Item as Model>::Ty:
        Model<Ty = <<I as Iterator>::Item as Model>::Ty>,
{
    type Item = I::Item;

    #[predicate]
    fn invariant(self) -> bool {
        // self.iter.invariant()
        I::invariant(self.iter)
    }

    #[predicate]
    fn completed(&mut self) -> bool {
        // self.iter.completed()
        I::completed(Mut::new((*self).iter, (!self).iter))
    }

    #[predicate]
    fn step(self, item: Self::Item, dist: Self) -> bool {
        // self.iter.step(item, dist.iter)
        I::step(self.iter, item, dist.iter)
    }

    fn next(&mut self) -> Option<I::Item> {
        self.iter.next();
        None
    }
}

fn main() {}
