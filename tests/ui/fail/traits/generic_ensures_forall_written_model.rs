//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The model that a crate writes for `Tagged<T>` is that of `T`, and nothing relates it to the vector that
// the value has: a call may not assume that it has the length of an array that stands for `T`.

use std::marker::PhantomData;
use thrust_macros::{context, ensures, law, predicate, proof_assert, requires};
use thrust_models::{forall, Model};

struct Tagged<T>(Vec<i64>, PhantomData<T>);

impl<T: Model> Model for Tagged<T> {
    type Ty = <T as Model>::Ty;
}

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

impl Good for Tagged<[i64; 2]> {
    #[predicate]
    fn good(x: Self) -> bool {
        x.len() == x.len()
    }

    fn all_good(x: Self) {}
}

#[context]
#[requires(true)]
#[ensures(forall(|x: T::Ty| T::good(x)))]
fn every<T: Good>(t: &T) {}

#[requires(true)]
#[ensures(true)]
fn take(w: Tagged<[i64; 2]>) {
    every(&w);
    proof_assert!(|w: Tagged<[i64; 2]>| w.len() == 2);
}

fn main() {
    take(Tagged(Vec::new(), PhantomData));
}
