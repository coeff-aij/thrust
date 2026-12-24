//@compile-flags: -C debug-assertions=off -A unused-variables -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Rejected, not Unsat. A raw SMT-LIB2 predicate names the derived predicate's symbol, as a dumped
// query shows it; a raw body is not read, so with a derived predicate in the crate it is taken to
// depend on it, and a trusted contract that mentions it is rejected.
use thrust_macros::{context, ensures, predicate, requires};
use thrust_models::{forall, Model};
use thrust_models::model::Int;
trait Iter {
    type Item;

    #[predicate(derived)]
    fn produces(self, item: Self::Item) -> bool;

    #[ensures(forall(|i| result == Some(i) ==> Self::produces(*self, i)))]
    fn next(&mut self) -> Option<Self::Item>;
}

#[derive(PartialEq, Clone, Copy)]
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
        if 0 <= self.n && self.n < 5 {
            let item = self.n;
            self.n += 1;
            Some(item)
        } else {
            None
        }
    }
}

#[thrust::predicate]
fn raw_bounded(s: Small, k: Int) -> bool {
    "(or (not (p_produces_144ae5f3420dedf265205d4ac5b068ff<Tuple<Box<Int>>> s k)) (< k 5))";
    true
}

#[thrust::trusted]
#[requires(true)]
#[ensures(raw_bounded(*r, k))]
fn below_five(r: &Small, k: isize) {} //~ ERROR: assumed without being checked against a body

fn main() {
    let s = Small { n: 0 };
    below_five(&s, 7);
    assert!(false);
}
