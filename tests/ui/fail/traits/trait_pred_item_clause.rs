//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `step` takes a value of the associated type, which `by_ref` and `twice` fix by a clause, each at a
// parameter of its own as `Iterator::cloned` and `copied` do, and `any` leaves open. The laws of the
// trait hold in each. None says that the step can be taken back.

use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::Model;

#[context]
trait It: Model {
    type Item: Model;

    #[predicate]
    fn step(self, item: Self::Item, to: Self) -> bool;

    #[predicate]
    fn reach(self, to: Self) -> bool;

    #[law]
    #[ensures(Self::reach(*a, *a))]
    fn refl(a: &Self) {}

    #[law]
    #[requires(Self::step(*a, *item, *b))]
    #[ensures(Self::reach(*a, *b))]
    fn one(a: &Self, item: &Self::Item, b: &Self) {}

    #[requires(Self::step(*self, *item, *to))]
    #[ensures(Self::reach(*self, *to) && Self::reach(*to, *to))]
    fn any(&self, item: &Self::Item, to: &Self) {}

    #[requires(Self::step(*self, *item, *to))]
    #[ensures(Self::reach(*self, *to))]
    fn by_ref<'a, V: Model>(&self, item: &&'a V, to: &Self)
    where
        Self: It<Item = &'a V>,
    {
        self.any(item, to)
    }

    #[requires(Self::step(*self, *item, *to))]
    #[ensures(Self::reach(*to, *self))]
    fn twice<'a, V: Model>(&self, item: &&'a V, to: &Self)
    where
        Self: It<Item = &'a V>,
    {
        self.by_ref(item, to)
    }
}

fn main() {}
