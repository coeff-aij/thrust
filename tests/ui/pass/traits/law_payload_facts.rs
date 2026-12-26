//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The law of `Option<T>` rests on that of `T`: the law of `Option<usize>` holds of payloads `>= 0`, such as
// that of `x`, once it is read.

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
        x >= 0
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
#[ensures(T::good(x))]
fn one<T: Good>(x: T) {}

#[requires(true)]
#[ensures(Option::<usize>::good(x))]
fn at_value(x: Option<usize>) {
    match x {
        Some(n) => {
            let _read = n;
        }
        None => {}
    }
}

fn main() {
    one(Some(3usize));
    at_value(Some(3));
}
