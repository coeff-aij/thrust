//@check-pass
//@compile-flags: -C debug-assertions=off -A unused-variables -A unused_parens -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper THRUST_SOLVER_TIMEOUT_SECS=60

// Figure fig:concrete (Section 2), as printed. Changes: the attributes are imported by `use`;
// `#[context]` on the impl block, and `#[derive(PartialEq)]` and a `Model` impl for `Range`, which
// the paper elides; `forall` is imported; a `main`.
use thrust_macros::{context, ensures, requires};
use thrust_models::{forall, Model};

#[derive(PartialEq)]
struct Range { start: i64, end: i64 }
impl Model for Range { type Ty = Range; }

#[context]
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
#[ensures(result == (*it).end - (*it).start)]
fn count(it: &mut Range) -> i64 {
    let mut n = 0;
    while let Some(_) = it.next() { n += 1; }
    n
}

fn main() {}
