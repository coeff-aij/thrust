//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_PER_INSTANCE_GENERICS=1

// A default method concluding `produces` of any item, called from `next` with each instance
// analyzed: the inferred relation includes every pair. Accepted, as `derived_client_requires`.
use thrust_macros::{context, ensures, predicate, requires};
use thrust_models::{forall, Model};
trait Iter {
    type Item;

    #[predicate(derived)]
    fn produces(self, item: Self::Item) -> bool;

    #[ensures(forall(|i| result == Some(i) ==> Self::produces(*self, i)))]
    fn next(&mut self) -> Option<Self::Item>;

    #[requires(true)]
    #[ensures(Self::produces(*self, k))]
    fn mark(&self, k: Self::Item) {}
}

#[derive(PartialEq)]
struct Small {
    n: isize,
}

impl Model for Small {
    type Ty = Small;
}

#[context]
impl Iter for Small {
    type Item = isize;

    fn next(&mut self) -> Option<Self::Item> {
        self.mark(42);
        if 0 <= self.n && self.n < 5 {
            let item = self.n;
            self.n += 1;
            Some(item)
        } else {
            None
        }
    }
}

fn main() {}
