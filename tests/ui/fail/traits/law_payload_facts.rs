//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The law of `Option<T>` rests on that of `T`, which is shown of the values of `usize`, `>= 0`: the law of
// `Option<usize>` holds of such payloads only, though no proof reads one.

use thrust_macros::{context, ensures, law, predicate, requires};
use thrust_models::{forall, Model};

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
        x != -1
    }

    fn all_good(x: Self) {}
}

// No unsigned value is read here: `T::all_good` gives what `T` has.
#[context]
impl<T: Good> Good for Option<T>
where
    Option<T>: Model<Ty = Option<T::Ty>>,
{
    #[predicate]
    fn good(x: Self) -> bool {
        match x {
            Some(v) => T::good(v),
            None => true,
        }
    }

    fn all_good(x: Self) {
        match x {
            Some(v) => T::all_good(v),
            None => {}
        }
    }
}

#[context]
#[requires(true)]
#[ensures(forall(|x: T::Ty| T::good(x)))]
fn every<T: Good>(_: T) {}

fn main() {
    every(None::<usize>);
    let zero = 0i64;
    assert!(zero == 1);
}
