//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A ghost made at a type parameter `V` is not checked where it is made to have the length of the array
// that `V` stands for. It is where the contract of `every` takes it for a value of `[i64; 2]`: the
// sequence of a `Vec` has any length.

use thrust_macros::{context, ensures, ghost, law, predicate, requires};
use thrust_models::{model::Seq, Ghost, Model};

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

impl Good for [i64; 2] {
    #[predicate]
    fn good(x: Self) -> bool {
        x.len() == 2
    }

    fn all_good(x: Self) {}
}

#[context]
#[requires(true)]
#[ensures(T::good(s))]
fn every<T: Good>(s: Ghost<T>) {}

#[context]
#[requires(true)]
#[ensures(result == g)]
fn convert<T: Model, V: Model<Ty = <T as Model>::Ty>>(g: Ghost<T>) -> Ghost<V> {
    ghost!(|g: Ghost<T>| -> V { g })
}

fn main() {
    let z = 0i64;
    let vec: Ghost<Vec<i64>> = ghost!(|z: i64| -> Vec<i64> { Seq::singleton(z) });
    every::<[i64; 2]>(convert::<Vec<i64>, [i64; 2]>(vec));
    assert!(z == 1);
}
