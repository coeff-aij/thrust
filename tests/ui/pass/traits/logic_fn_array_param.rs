//@check-pass
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// `of` returns its argument, declared as `[i64; 2]`: its value is checked to have length 2 where the
// argument has, so it is a value of `Self` at `[i64; 2]`.

use thrust_macros::{context, ensures, law, logic, predicate, requires};
use thrust_models::Model;

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[logic]
    fn of(a: [i64; 2]) -> Self;

    #[logic]
    fn of_ref(a: &[i64; 2]) -> Self;

    #[law]
    #[ensures(Self::good(x))]
    fn all_good(x: Self);
}

impl Good for [i64; 2] {
    #[predicate]
    fn good(x: Self) -> bool {
        x.len() == 2
    }

    #[logic]
    fn of(a: [i64; 2]) -> Self {
        a
    }

    #[logic]
    fn of_ref(a: &[i64; 2]) -> Self {
        *a
    }

    fn all_good(x: Self) {}
}

#[context]
#[requires(true)]
#[ensures(T::good(T::of(a)) && T::good(T::of_ref(&a)))]
fn of_is_good<T: Good>(_t: T, a: [i64; 2]) {}

fn main() {
    let z = 0i64;
    of_is_good([z, z], [z, z]);
    assert!(z == 0);
}
