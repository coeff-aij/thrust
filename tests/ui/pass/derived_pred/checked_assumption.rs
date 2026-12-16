//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `g`'s `ensures` has `produces` negated, and `main` assumes it after the call. The assumption
// is proven in the system, by `g`'s body, of the relation the solver picks; that relation
// contains the least one, so the negated fact holds of the least one too. Accepted.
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

#[requires((*r).start >= 0)]
#[ensures(Range::produces(*r, k) ==> k >= 0)]
fn g(r: &Range, k: isize) {}

fn main() {
    let r = Range { start: 0, end: 5 };
    g(&r, -1);
}
