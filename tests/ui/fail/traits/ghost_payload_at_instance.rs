//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/traits/ghost_payload_at_instance.rs`: `z - 1` is no `usize` at `z == 0`, which
// the `ghost!` has to check, or the contract of `every` gives `0 - 1 >= 0`.

use thrust_macros::{context, ensures, ghost, law, predicate, requires};
use thrust_models::{forall, Ghost, Model};

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

impl Good for usize {
    #[predicate]
    fn good(x: Self) -> bool {
        x >= 0
    }

    fn all_good(x: Self) {}
}

#[context]
#[requires(true)]
#[ensures(forall(|y: T::Ty| x == Some(y) ==> T::good(y)))]
fn every<T: Good>(x: Ghost<Option<T>>) {}

fn main() {
    let z = 0usize;
    let g: Ghost<Option<usize>> = ghost!(|z: usize| -> Option<usize> { Some(z - 1) });
    every::<usize>(g);
    assert!(z == 1);
}
