//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper
use thrust_macros::{ensures, predicate, requires};
use thrust_models::Model;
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

struct Range {
    start: i64,
    end: i64,
}

impl Model for Range {
    type Ty = Range;
}

impl Iterator for Range {
    type Item = i64;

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
    fn invariant(self) -> bool {
        true
    }

    #[predicate]
    fn completed(&mut self) -> bool {
        // (tuple_proj<Int-Int>.0 self) is equivalent to self.start
        // !(*self.start < *self.end) && *self == !self is written as following:
        !((*self).start < (*self).end)
        && (*self).start == (!self).start
        && (*self).end == (!self).end
    }

    #[predicate]
    fn step(self, item: Self::Item, dist: Self) -> bool {
        // self.end == dist.end && self.start == item && self.start + 1 == dist.start
        // is written as following:
        self.end == dist.end && self.start == item && self.start + 1 == dist.start
    }
}

fn main() {
    let mut range = Range {
        start: 0,
        end: 5,
    };

    let opt = range.next();
    assert!(matches!(opt, Some(0)));
    assert!(range.start == 1 && range.end == 5)
}
