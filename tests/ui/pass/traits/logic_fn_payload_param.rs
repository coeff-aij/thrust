//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// A formula may apply `of` to `Some(-1)`, so the body tests the payload to give a value of `Self` at
// `Option<usize>`.

use thrust_macros::{context, ensures, law, logic, predicate, requires};
use thrust_models::Model;

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[logic]
    fn of(o: Option<usize>) -> Self;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

impl Good for Option<usize> {
    #[predicate]
    fn good(x: Self) -> bool {
        match x {
            Some(n) => n >= 0,
            None => true,
        }
    }

    #[logic]
    fn of(o: Option<usize>) -> Self {
        match o {
            Some(n) => {
                if n >= 0 {
                    Some(n)
                } else {
                    None
                }
            }
            None => None,
        }
    }

    fn all_good(x: Self) {
        if let Some(n) = x {
            let _n = n;
        }
    }
}

#[context]
#[requires(true)]
#[ensures(T::good(T::of(o)))]
fn of_is_good<T: Good>(_t: T, o: Option<usize>) {}

fn main() {
    let z = 0i64;
    of_is_good::<Option<usize>>(None, Some(1));
    assert!(z == 0);
}
