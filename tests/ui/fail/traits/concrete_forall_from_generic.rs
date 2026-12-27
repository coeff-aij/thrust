//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A variable at `T::Ty` ranges over what the proof for every `T` speaks of, where `usize` has no negative
// value, and one at `usize` over every integer, as its type is written: the one says nothing of -1.

use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::{forall, Model};

trait Negative: Model + Sized {
    #[predicate]
    fn negative(x: Self) -> bool;

    #[law]
    #[requires(Self::negative(x))]
    #[ensures(false)]
    fn none(x: Self);
}

impl Negative for usize {
    #[predicate]
    fn negative(x: Self) -> bool {
        x < 0
    }

    fn none(x: Self) {}
}

#[context]
#[requires(true)]
#[ensures(forall(|x: T::Ty| !T::negative(x)))]
fn none_negative<T: Negative>(_t: T) {}

#[requires(forall(|x: <usize as Model>::Ty| !(x < 0)))]
#[ensures(true)]
fn of_every_integer(z: i64) {
    assert!(z == 1);
}

fn main() {
    none_negative(1usize);
    of_every_integer(0);
}
