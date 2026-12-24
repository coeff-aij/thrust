//@compile-flags: -C debug-assertions=off -A unused-variables -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Rejected, not Unsat. A trusted contract has `produces` in a premise: a statement of a relation
// the inferred one need not be, which could make `main`'s assertion unreachable.
use thrust_macros::{context, ensures, predicate, requires};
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

#[thrust::trusted]
#[requires((*r).start == 0)]
#[ensures(Range::produces(*r, k) ==> k != 7)]
fn never_seven(r: &Range, k: isize) {} //~ ERROR: assumed without being checked against a body

fn main() {
    let r = Range { start: 0, end: 5 };
    never_seven(&r, 7);
    assert!(false);
}
