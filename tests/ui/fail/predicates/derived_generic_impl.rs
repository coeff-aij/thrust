//@compile-flags: -C debug-assertions=off -A unused-variables -A dead_code
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// Rejected. A generic impl verified once over its type parameters may not leave a derived
// predicate out: each instance needs a relation of its own, which only analyzing the impl at each
// instance gives (`THRUST_PER_INSTANCE_GENERICS=1`, `derived_generic_law_instance.rs`).
use thrust_macros::{context, predicate, requires};
use thrust_models::Model;
trait Iter {
    type Item;

    #[predicate(derived)]
    fn produces(self, item: Self::Item) -> bool;

    fn next(&mut self) -> Option<Self::Item>;
}

#[derive(PartialEq)]
struct Rep<T> {
    v: T,
}

impl<T: Model> Model for Rep<T> {
    type Ty = Rep<T::Ty>;
}

#[context]
impl<T: Copy + Model> Iter for Rep<T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        Some(self.v)
    }
}

#[requires(<Rep<isize> as Iter>::produces(*r, x) ==> x == 0)]
fn client(r: &Rep<isize>, x: isize) {} //~ ERROR: the derived predicate

fn main() {}
