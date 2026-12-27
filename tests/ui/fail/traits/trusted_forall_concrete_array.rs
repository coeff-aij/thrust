//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// As `trusted_forall_concrete_payload.rs`, at an array: a variable written at its model ranges over the
// sequences of every length.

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
#[predicate]
fn every_good<T: Good>(_y: T) -> bool {
    forall(|x: <T as Model>::Ty| T::good(x))
}

#[thrust::trusted]
#[requires(every_good::<[i64; 2]>(a))]
#[ensures(forall(|x: <[i64; 2] as Model>::Ty| <[i64; 2] as Good>::good(x)))]
fn every_array(a: [i64; 2]) {}

fn main() {
    let z = 0i64;
    every_array([z, z]);
    assert!(z == 1);
}
