//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `s[0]` of an empty sequence is of the sort of `T` and need not be a value of the type that stands for
// `T`. Were the `forall` to range over the arrays there, the two calls would give that one sequence has
// the lengths 2 and 3.

use thrust_macros::{context, ensures, ghost, predicate, requires};
use thrust_models::model::{Int, Seq};
use thrust_models::{forall, Ghost, Model};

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

impl Good for [i64; 3] {
    #[predicate]
    fn good(x: Self) -> bool {
        x.len() == 3
    }
}

#[context]
#[requires(forall(|x: T::Ty| T::good(x)))]
#[ensures(T::good(s[0]))]
fn first<T: Good>(s: Ghost<Seq<T::Ty>>, _t: T) {}

fn main() {
    let z = 0i64;
    let e: Ghost<Seq<Seq<Int>>> = ghost!(|z: i64| -> Seq<Seq<Int>> { Seq::empty() });
    first(e, [z, z]);
    first(e, [z, z, z]);
    assert!(z == 1);
}
