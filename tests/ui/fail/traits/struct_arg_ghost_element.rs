//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `first` is proved for a pair whose elements are values of `T`. At `[i64; 2]` the ghost in the pair has
// an element of length 0, which the call has to be checked for: the law of `T` holds only of arrays.

use thrust_macros::{context, ensures, ghost, law, predicate, requires};
use thrust_models::model::{Int, Seq};
use thrust_models::{Ghost, Model};

struct Pair<T: Model> {
    s: Ghost<Seq<T::Ty>>,
    t: T,
}

impl<T: Model> Model for Pair<T> {
    type Ty = (Seq<T::Ty>, T::Ty);
}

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
#[ensures(T::good(p.0[0]))]
fn first<T: Good>(p: Pair<T>) {}

fn main() {
    let z = 0i64;
    let s: Ghost<Seq<Seq<Int>>> =
        ghost!(|z: i64| -> Seq<Seq<Int>> { Seq::singleton(Seq::empty()) });
    first(Pair { s, t: [z, z] });
    assert!(z == 1);
}
