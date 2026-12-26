//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/traits/trusted_ghost_at_instance.rs`: a sequence of length 1 is no `[i64; 2]`.

use thrust_macros::{context, ensures, ghost, predicate, requires};
use thrust_models::{forall, model::Seq, Ghost, Model};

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

#[thrust::trusted]
#[context]
#[requires(forall(|y: T::Ty| T::good(y)))]
#[ensures(T::good(x))]
fn is_good<T: Good>(x: Ghost<T>) {}

fn main() {
    let z = 0i64;
    let g: Ghost<[i64; 2]> = ghost!(|z: i64| -> [i64; 2] { Seq::singleton(z) });
    is_good::<[i64; 2]>(g);
    assert!(z == 1);
}
