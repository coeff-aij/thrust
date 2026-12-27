//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `one` is proved for values of its type parameter. `bad`, made by `convert` where nothing asks its length,
// is none at `Ghost<[i64; 2]>`: were the `forall` to range over the sequences of length 2 there, the call
// would give that `bad` has that length.

use thrust_macros::{context, ensures, ghost, predicate, requires};
use thrust_models::model::Seq;
use thrust_models::{forall, Ghost, Model};

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;
}

impl Good for Ghost<[i64; 2]> {
    #[predicate]
    fn good(x: Self) -> bool {
        x.len() == 2
    }
}

#[context]
#[requires(true)]
#[ensures(result == g)]
fn convert<T: Model, V: Model<Ty = <T as Model>::Ty>>(g: Ghost<T>) -> Ghost<V> {
    ghost!(|g: Ghost<T>| -> V { g })
}

#[context]
#[requires(forall(|x: T::Ty| T::good(x)))]
#[ensures(T::good(t))]
fn one<T: Good>(t: T) {}

fn main() {
    let z = 0i64;
    let v: Ghost<Vec<i64>> = ghost!(|| -> Vec<i64> { Seq::empty() });
    let bad = convert::<Vec<i64>, [i64; 2]>(v);
    one(bad);
    assert!(z == 1);
}
