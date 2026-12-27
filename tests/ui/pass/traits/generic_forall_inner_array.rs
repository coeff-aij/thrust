//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// An array keeps its length inside another type: a `forall` over `(T::Ty, Int)` at `[i64; 2]`, and one
// over `T::Ty` at `([i64; 2], i64)`, are known of the values whose arrays have length 2.

use thrust_macros::{context, ensures, law, lemma, predicate, requires, use_lemma};
use thrust_models::{forall, model::Int, Model};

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

#[lemma]
#[requires(true)]
#[ensures(a.len() == 2)]
fn has_len_two(a: [i64; 2]) {}

impl Good for ([i64; 2], i64) {
    #[predicate]
    fn good(x: Self) -> bool {
        x.0.len() == 2
    }

    fn all_good(x: Self) {
        use_lemma!(has_len_two(x.0));
    }
}

#[context]
#[requires(true)]
#[ensures(forall(|x: T::Ty| T::good(x)))]
fn every<T: Good>(_t: T) {}

#[context]
#[requires(true)]
#[ensures(forall(|p: (T::Ty, Int)| T::good(p.0)))]
fn every_first<T: Good>(_t: T) {}

fn main() {
    let z = 0i64;
    every_first([z, z]);
    every(([z, z], z));
    assert!(z == 0);
}
