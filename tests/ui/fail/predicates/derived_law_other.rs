//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off -A unused-variables -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Unsat. A law of another trait states that `Small` yields nothing where `ok` holds, and `Unit`
// inherits it with `ok` true: the law, checked for `Unit`, and `next`'s rule contradict each
// other whatever relation is inferred, since the derived predicate depends on no forall predicate
// and so cannot be chosen after `ok`.
use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::{forall, Model};
trait Iter {
    type Item;

    #[predicate(derived)]
    fn produces(self, item: Self::Item) -> bool;

    #[ensures(forall(|i| result == Some(i) ==> Self::produces(*self, i)))]
    fn next(&mut self) -> Option<Self::Item>;
}

// Yields 0, 1, 2, 3, 4 from 0.
#[derive(PartialEq)]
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

trait Other {
    #[predicate]
    fn ok(self) -> bool;

    #[law]
    #[ensures(Self::ok(*a) ==> !Small::produces(*r, k))]
    fn nothing(a: &Self, r: &Small, k: isize) {}
}

#[derive(PartialEq, Clone, Copy)]
struct Unit;

impl Model for Unit {
    type Ty = Unit;
}

impl Other for Unit {
    #[predicate]
    fn ok(self) -> bool {
        true
    }
}

#[requires(T::ok(*t))]
#[ensures(!Small::produces(*r, k))]
fn g<T: Other + Model>(t: &T, r: &Small, k: isize) where <T as Model>::Ty: Model<Ty = <T as Model>::Ty> {}

fn main() {
    let mut s = Small { n: 0 };
    g(&Unit, &s, 0);
    if let Some(v) = s.next() {
        assert!(false);
    }
}
