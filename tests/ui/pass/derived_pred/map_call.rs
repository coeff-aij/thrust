//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
use thrust_macros::{ensures, predicate, requires};
use thrust_models::implies;
use thrust_models::Model;
// `Map` over `Range` with a partial closure, with `produces` declared derived: `Range` leaves it undefined, and
// the solver infers it from what `Range::next` concludes of it (its two `ensures` over
// `produces`), the least fixpoint being `start <= item < end`. `Map` defines its own. `main`
// only assumes `Range::produces`, inside `Map::invariant`'s antecedent, so the predicate is
// concluded only by `Range`'s impl.
use thrust_models::model::{Closure, Mut};
use thrust_models::{exists, forall};

// The step form of the iterator specification, Thrust's own: `step(self, item, dist)` relates
// one call of `next` to its successor state, and the unary `produces(self, item)` says `item` is
// among what `self` may still produce. `produces` is monotone under `next`, which makes a guard
// over it inductive where a guard over `step` (one call ahead) is not.
trait Iterator {
    type Item;

    #[predicate]
    fn step(self, item: Self::Item, dist: Self) -> bool;

    #[predicate(derived)]
    fn produces(self, item: Self::Item) -> bool;

    #[predicate]
    fn completed(&mut self) -> bool;

    #[predicate]
    fn invariant(self) -> bool {
        true
    }

    #[requires(Self::invariant(*self))]
    #[ensures(Self::invariant(!self))]
    #[ensures(result == None ==> Self::completed(self))]
    #[ensures(forall(|i| result == Some(i) ==> Self::step(*self, i, !self)))]
    #[ensures(forall(|i| result == Some(i) ==> Self::produces(*self, i)))]
    #[ensures(forall(|i| Self::produces(!self, i) ==> Self::produces(*self, i)))]
    fn next(&mut self) -> Option<Self::Item>;
}

struct Map<I, F> {
    // The inner iterator
    iter: I,
    // The mapper
    func: F,
}

impl<I: Model, F> Model for Map<I, F> {
    type Ty = Map<<I as Model>::Ty, Closure<F>>;
}

impl<I: Iterator + Model, B: Model, F: Fn(I::Item) -> B> Iterator for Map<I, F>
where
    <I as Model>::Ty: PartialEq,
    <I as Iterator>::Item: Model,
    <<I as Iterator>::Item as Model>::Ty:
        Model<Ty = <<I as Iterator>::Item as Model>::Ty> + PartialEq,
{
    type Item = B;

    fn next(&mut self) -> Option<Self::Item> {
        match self.iter.next() {
            Some(v) => {
                Some((self.func)(v))
            }
            None => None,
        }
    }

    #[predicate]
    fn invariant(self) -> bool {
        I::invariant(self.iter)
        && forall(|i: <<I as Iterator>::Item as Model>::Ty|
            implies(I::produces(self.iter, i), thrust_macros::pre!((self.func)(i))))
    }

    #[predicate]
    fn completed(&mut self) -> bool {
        I::completed(Mut::new((*self).iter, (!self).iter)) && (*self).func == (!self).func
    }

    #[predicate]
    fn step(self, item: Self::Item, dist: Self) -> bool {
        exists(|i: <<I as Iterator>::Item as Model>::Ty|
            I::step(self.iter, i, dist.iter)
            && thrust_macros::pre!((self.func)(i))
            && thrust_macros::post!((self.func)(i), item)
            && self.func == dist.func)
    }

    #[predicate]
    fn produces(self, item: Self::Item) -> bool {
        exists(|j: <<I as Iterator>::Item as Model>::Ty|
            I::produces(self.iter, j)
            && thrust_macros::pre!((self.func)(j))
            && thrust_macros::post!((self.func)(j), item))
    }
}

#[derive(PartialEq)]
struct Range {
    start: isize,
    end: isize,
}

impl Model for Range {
    type Ty = Range;
}

impl Iterator for Range {
    type Item = isize;

    fn next(&mut self) -> Option<Self::Item> {
        if self.start < self.end {
            let item = self.start;
            self.start += 1;
            Some(item)
        } else {
            None
        }
    }

    #[predicate]
    fn completed(&mut self) -> bool {
        !((*self).start < (*self).end) && *self == !self
    }

    #[predicate]
    fn step(self, item: Self::Item, dist: Self) -> bool {
        self.start < self.end
        && self.end == dist.end
        && self.start == item
        && self.start + 1 == dist.start
    }
}

// The call site the guard is for: the mapper is only defined for positive
// arguments, and every item a `1..5` range can produce is positive.
fn main() {
    let f =
        #[requires(0 < x && x < 100)]
        #[ensures(result == x + 1)]
        |x: isize| -> isize { x + 1 };
    let mut m = Map {
        iter: Range { start: 1, end: 5 },
        func: f,
    };
    let _ = m.next();
}
