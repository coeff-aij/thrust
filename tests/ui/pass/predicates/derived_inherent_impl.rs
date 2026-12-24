//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An inherent impl of `Range` concludes `produces` of an item `next` never yields. Accepted, as
// `derived_client_requires`.
use thrust_macros::{context, ensures, predicate};
use thrust_models::{forall, Model};
trait Iter {
    type Item;

    #[predicate(derived)]
    fn produces(self, item: Self::Item) -> bool;

    #[ensures(forall(|i| result == Some(i) ==> Self::produces(*self, i)))]
    fn next(&mut self) -> Option<Self::Item>;
}

#[derive(PartialEq)]
struct Range {
    start: isize,
    end: isize,
}

impl Model for Range {
    type Ty = Range;
}

#[context]
impl Iter for Range {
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
}

impl Range {
    #[ensures(Range::produces(r, i))]
    fn claim(r: Range, i: isize) {}
}

fn main() {
    Range::claim(Range { start: 0, end: 5 }, 7);
}
