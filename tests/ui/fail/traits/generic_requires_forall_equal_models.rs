//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `v` has the model of a `T` without being a value of `T`. Were the `forall` to range over the arrays of
// length 2, the call would give that the empty vector has that length.

use thrust_macros::{context, ensures, predicate, requires};
use thrust_models::{forall, Model};

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;
}

impl Good for [i64; 2] {
    #[predicate]
    fn good(x: Self) -> bool {
        x.len() == 2
    }
}

#[context]
#[requires(forall(|x: T::Ty| T::good(x)))]
#[ensures(T::good(v))]
fn other<T: Good, V: Model<Ty = <T as Model>::Ty>>(_t: T, v: V) {}

fn main() {
    let z = 0i64;
    let v: Vec<i64> = Vec::new();
    other([z, z], v);
    assert!(z == 1);
}
