//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -Aunused_variables -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A variable at `usize` ranges over every integer, as its type is written, and one at `T::Ty` over what the
// proof for every `T` speaks of, where `usize` has no negative value: the witness -1 of the one is none
// of the other.

use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::{exists, Model};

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
#[requires(exists(|x: T::Ty| T::negative(x)))]
#[ensures(false)]
fn impossible<T: Negative>(_t: T) {}

#[requires(exists(|x: <usize as Model>::Ty| x < 0))]
#[ensures(true)]
fn of_every_integer(z: i64) {
    impossible(1usize);
    assert!(z == 1);
}

fn main() {
    of_every_integer(0);
}
