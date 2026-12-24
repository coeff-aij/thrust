//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A loop invariant concludes `produces` (in a disjunction) at the back edge. Accepted, as
// `derived_client_requires`.
use thrust_macros::{context, ensures, invariant, predicate};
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

fn main() {
    let mut r = Range { start: 0, end: 5 };
    let mut k: isize = 0;
    while k < 3 {
        invariant!(|r: Range, k: isize| Range::produces(r, k) || k >= 0);
        k += 1;
        r.start += 0;
    }
}
