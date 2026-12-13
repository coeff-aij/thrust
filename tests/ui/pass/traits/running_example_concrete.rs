//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables -A unused_parens
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60
use thrust_models::{forall, Model};
// The running example before generics: a concrete `Range` with an inherent `next`, consumed by
// a concrete `count` whose loop invariant is inferred. No trait, no type parameter, so the
// query is plain Horn clauses; the paper's first rung. `running_example.rs` is the same program
// with `Iterator` as a trait, `Map` as a generic adapter and `count` generic over it.
#[derive(PartialEq)]
struct Range {
    start: isize,
    end: isize,
}

impl Model for Range {
    type Ty = Range;
}

impl Range {
    #[thrust_macros::ensures(result == None ==> !((*self).start < (*self).end) && *self == !self)]
    #[thrust_macros::ensures(forall(|i|
        result == Some(i)
        ==> ((*self).start < (*self).end
            && i == (*self).start
            && (!self).start == i + 1
            && (!self).end == (*self).end)))]
    fn next(&mut self) -> Option<isize> {
        if self.start < self.end {
            let item = self.start;
            self.start += 1;
            Some(item)
        } else {
            None
        }
    }
}

#[thrust_macros::context]
#[thrust_macros::requires((*it).start <= (*it).end)]
fn count(it: &mut Range) -> usize {
    let mut n = 0;
    let b = it;
    while let Some(_) = b.next() {
        n += 1;
    }
    n
}

fn main() {
    let mut r = Range { start: 1, end: 5 };
    let n = count(&mut r);
    assert!(n >= 0);
}
