//@error-in-other-file: Unsat
//@compile-flags: -Adead_code -C debug-assertions=off
//@rustc-env: THRUST_SOLVER=tests/thrust-pcsat-wrapper

// The twin of `pass/traits/logic_fn_fixed_array_result.rs`: the value of `moved` has length 3, so it is
// no `[i64; 2]`, and the contract proved over `T` would contradict it.

use thrust_macros::{context, ensures, law, logic, predicate, requires};
use thrust_models::Model;

trait Good: Model + Sized {
    #[predicate]
    fn good(x: Self) -> bool;

    #[logic]
    fn moved(x: Self) -> Self;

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
    fn moved(x: Self) -> Self {
        x.push(x[0])
    }

    fn all_good(x: Self) {}
}

#[context]
#[requires(true)]
#[ensures(T::good(T::moved(x)))]
fn moved_is_good<T: Good>(x: T) {}

fn main() {
    let z = 0i64;
    moved_is_good([z, z]);
    assert!(z == 1);
}
