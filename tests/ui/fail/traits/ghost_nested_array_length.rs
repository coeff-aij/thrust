//@error-in-other-file: Unsat
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/traits/ghost_nested_array_length.rs`: the inner array is empty, so `every` would
// give `0 == 2` and the wrong `assert!` would verify.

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
#[ensures(T::good(s[0]))]
fn every<T: Good>(s: Ghost<[T; 1]>) {}

fn main() {
    let z = 0i64;
    let g: Ghost<[[i64; 2]; 1]> =
        ghost!(|z: i64| -> [[i64; 2]; 1] { Seq::singleton(Seq::empty()) });
    every::<[i64; 2]>(g);
    assert!(z == 1);
}
