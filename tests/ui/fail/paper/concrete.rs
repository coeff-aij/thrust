//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables -A unused_parens -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// The pass test of the same name with `count`'s postcondition `result > 0`, which Section 2
// says has no solution: the empty range exits the loop with `n == 0`.
use thrust_macros::{ensures, requires};
use thrust_models::{forall, Model};

#[derive(PartialEq)]
struct Range { start: i64, end: i64 }
impl Model for Range { type Ty = Range; }

impl Range {
    #[ensures(result == None ==> !((*self).start < (*self).end) && *self == !self)]
    #[ensures(forall(|i|
        result == Some(i)
        ==> ((*self).start < (*self).end
            && i == (*self).start
            && (!self).start == i + 1
            && (!self).end == (*self).end)))]
    fn next(&mut self) -> Option<i64> {
        if self.start < self.end { let item = self.start; self.start += 1; Some(item) }
        else { None }
    }
}
#[requires((*it).start <= (*it).end)]
#[ensures(result > 0)]
fn count(it: &mut Range) -> i64 {
    let mut n = 0;
    while let Some(_) = it.next() { n += 1; }
    n
}

fn main() {}
