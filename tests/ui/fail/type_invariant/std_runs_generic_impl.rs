//@compile-flags: -Adead_code -C debug-assertions=off
use thrust_macros::predicate;
use thrust_models::Model;
// `W<T>`'s `clone` takes std.rs's contract and is verified over `T` and at the instances verified
// code calls it at. std's `Option::<W<C>>::clone` runs it at `W<C>`, where nothing analyzed it,
// and `W<C>`'s invariant, which holds `C`'s, is assumed there and checked by nobody.
struct C {
    n: u32,
}

impl Model for C {
    type Ty = Self;
}

impl Invariant for C {
    #[predicate]
    fn invariant(self) -> bool {
        self.n % 2 == 0
    }
}

impl Clone for C {
    fn clone(&self) -> Self {
        if self.n % 2 == 1 { C { n: 0 } } else { C { n: self.n } }
    }
}

struct W<T>(T);

impl<T: Invariant> Invariant for W<T> {
    #[predicate]
    fn invariant(self) -> bool {
        <T as Invariant>::invariant(self)
    }
}

impl<T: Model> Model for W<T> {
    type Ty = T::Ty;
}

impl<T: Clone + Model> Clone for W<T> {
    fn clone(&self) -> Self { //~ ERROR: which Thrust does not analyze, runs it
        W(self.0.clone())
    }
}

fn main() {
    let o = Some(W(C { n: 2 }));
    let p = o.clone();
    match p {
        Some(w) => assert!(w.0.n == 2),
        None => {}
    }
}
