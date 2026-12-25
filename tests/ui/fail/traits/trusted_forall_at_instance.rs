//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/traits/trusted_forall_at_instance.rs`: were the variable of the trusted contract to
// range over every sequence and that of the predicate over those of length 2, the call would give a
// contradiction.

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
#[context]
#[requires(every_good::<T>(t))]
#[ensures(forall(|x: T::Ty| T::good(x)))]
fn every<T: Good>(t: T) {}

fn main() {
    let z = 0i64;
    every([z, z]);
    assert!(z == 1);
}
