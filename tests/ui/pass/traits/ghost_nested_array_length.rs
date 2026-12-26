//@check-pass
//@compile-flags: -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A ghost value of an array type has the length of every array in it, which the law of `[i64; 2]`
// that `every` was proved with relies on.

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
        ghost!(|z: i64| -> [[i64; 2]; 1] {
            Seq::singleton(Seq::singleton(z).concat(Seq::singleton(z)))
        });
    every::<[i64; 2]>(g);
    assert!(z == 0);
}
