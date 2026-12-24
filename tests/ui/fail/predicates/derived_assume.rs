//@compile-flags: -C debug-assertions=off -A unused-variables -A dead_code

// Rejected, not Unsat. An `assume!` with `produces` in it states a relation the inferred one need
// not be: the solver could choose `produces` to make it false and `main`'s assertion unreachable.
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

// The second `assume!` of one macro's expansion is checked too, though both have its span. The
// variables are passed in, as a `macro_rules!` body cannot name the caller's.
macro_rules! assume_two {
    ($r:ident, $k:ident) => {
        thrust_macros::assume!(|$k: isize| $k == 7);
        thrust_macros::assume!(|$r: Range, $k: isize| !Range::produces($r, $k));
    };
}

fn main() {
    let r = Range { start: 0, end: 5 };
    let k: isize = 7;
    assume_two!(r, k); //~ ERROR: an `assume!` mentions a derived predicate
    assert!(false);
}
